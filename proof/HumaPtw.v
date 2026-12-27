From Coq Require Import List ZArith Bool PeanoNat.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaPtw Require Import Verification.
Import ListNotations SZNotations SignalIds.
Open Scope Z_scope.
Definition vector z wid : Value := HMapBits #{z, wid, false}.
Definition stim z l : State := HMapStr [(pte, vector z 32); (level, vector (Z.b2z l) 1)].
Definition body := match generated_module with VModuleDeclAnsi _ _ _ items => items end.
Fixpoint elements (items:@VModuleItems vid) : list (@VModuleItem vid) :=
match items with VModuleItemsOne a => [a] | VModuleItemsCons a b => a::elements b end.
From coqutil.Z Require Import BitOps.
From Coq Require Import Lia.
Definition flag b := vector (Z.b2z b) 1.
Definition one := trsVModuleItem generated_decls fmapEmpty HMapEmpty fmapEmpty.
Definition take_step (i:nat) (s:IFF) :=
  match nth_error (elements body) i with
  | Some item => match one item s with
                 | Sret s' => s' | Fail _ => s end
  | None => s
  end.
Definition final_step (s:IFF) :=
  match nth_error (elements body) 20 with
  | Some item => one item s
  | None => Fail TrsFatal
  end.
Definition rows := list (vid * Value).
Definition frame (rs:rows) : IFF := (HMapStr rs, HMapEmpty).
Definition inputs z l : rows := [(pte, vector z 32); (level, flag l)].
Definition widened z : rows := [(pte_w,vector z 64)].
Definition bits a b c d : rows := [(v,flag a);(r,flag b);(w,flag c);(x,flag d);(rsvd_hi,flag false)].
Definition fields z := bits (Z.testbit z 0) (Z.testbit z 1) (Z.testbit z 2) (Z.testbit z 3).
Definition control bad enc mis : rows := [(reserved,flag bad); (is_leaf_enc,flag enc); (misaligned,flag mis)].
Definition outputs f p t : rows := [(fault,flag f); (pointer,flag p); (leaf,flag t)].
Definition payload z : rows := [(ppn,vector (bitSlice z 10 30) 20); (perm,vector (bitSlice z 0 8) 8)].
Definition bad_pte z := negb (Z.testbit z 0) || (negb (Z.testbit z 1) && Z.testbit z 2).
Definition encoded z := Z.testbit z 1 || Z.testbit z 3.
Definition mismatch z l := l && negb (bitSlice z 10 20 =? 0).
Definition flags (l bad enc mis : bool) := outputs (bad || (if enc then mis else negb l))
  (negb bad && negb enc && l) (negb bad && enc && negb mis).
Definition controls z l := control (bad_pte z) (encoded z) (mismatch z l).
Definition result z l := flags l (bad_pte z) (encoded z) (mismatch z l).
Definition solution z l := frame (inputs z l ++ widened z ++ fields z ++ controls z l ++ result z l ++ payload z).
Definition norm64 z := Z.land ((((z mod 2^32) mod 2^64) mod 2^64)) (Z.ones 64).
Lemma norm64_ok z : 0 <= z < 2^32 -> norm64 z = z.
Proof.
  intro Hz. unfold norm64. rewrite Z.land_ones by lia.
  repeat rewrite !Z.mod_mod by lia. rewrite (Z.mod_small z (2^32)) by lia. rewrite Z.mod_small by lia. reflexivity.
Qed.
Definition suffix (again:bool) (rest:rows) := if again then rest else [].
Definition stage0 again z l := frame (inputs z l ++ suffix again
  (widened z ++ fields z ++ controls z l ++ result z l ++ payload z)).
Definition stage1 again z l z64 := frame (inputs z l ++ widened z64 ++ suffix again
  (fields z ++ controls z l ++ result z l ++ payload z)).
Definition stage2 again z l field := frame (inputs z l ++ widened z ++ field ++ suffix again
  (controls z l ++ result z l ++ payload z)).
Definition stage3 again z l ctl := frame (inputs z l ++ widened z ++ fields z ++ ctl ++ suffix again
  (result z l ++ payload z)).
Definition stage4 again z l out := frame (inputs z l ++ widened z ++ fields z ++ controls z l ++ out ++ suffix again
  (payload z)).
Lemma step9 again z l : 0 <= z < 2^32 ->
  take_step 9 (stage0 again z l) = stage1 again z l z.
Proof.
  intro Hz. transitivity (stage1 again z l (norm64 z)).
  - destruct again; reflexivity.
  - rewrite norm64_ok by assumption. reflexivity.
Qed.
Definition read_bits s := take_step 14 (take_step 13 (take_step 12 (take_step 11 (take_step 10 s)))).
Lemma read_fields again z l : 0 <= z < 2^32 ->
  read_bits (stage1 again z l z) = stage2 again z l (fields z).
Proof.
  intro Hz. transitivity (stage2 again z l (fields (z mod 2^64))).
  - destruct again; reflexivity.
  - rewrite Z.mod_small by lia. reflexivity.
Qed.
Definition ctl_step s := take_step 17 (take_step 16 (take_step 15 s)).
Definition sz_bit b := #{Z.b2z b,1,false}.
Definition high_bad a b c := negb (szIsZero
  (szBLOr (szUNot (sz_bit a)) (szBLAnd (szUNot (sz_bit b)) (sz_bit c)))) ||
  negb (szIsZero (sz_bit false)).
Definition high_leaf b d := negb (szIsZero (sz_bit b)) || negb (szIsZero (sz_bit d)).
Definition high_mis l part :=
  negb (szIsZero (sz_bit l)) && negb (szIsZero (szBNEq #{part,10,false} #{0,10,false})).
Lemma high_mis_ok l part : 0 <= part < 2^10 -> high_mis l part = l && negb (part =? 0).
Proof.
  intro Hp. change (negb (szIsZero (sz_bit l)) &&
    negb (szIsZero (sz_bit (negb ((part mod 2^10) =? 0)))) = (l && negb (part =? 0)))%bool.
  rewrite Z.mod_small by assumption. destruct l, (part =? 0); reflexivity.
Qed.
Lemma control_fields again z l : 0 <= z < 2^32 ->
  ctl_step (stage2 again z l (fields z)) = stage3 again z l (controls z l).
Proof.
  intro Hz. transitivity (stage3 again z l
    (control (high_bad (Z.testbit z 0) (Z.testbit z 1) (Z.testbit z 2))
             (high_leaf (Z.testbit z 1) (Z.testbit z 3))
             (high_mis l (bitSlice (z mod 2^64) 10 20)))).
  - destruct again; reflexivity.
  - rewrite Z.mod_small by lia. rewrite high_mis_ok by apply (bitSlice_bounds 10 20).
    unfold controls, bad_pte, encoded, mismatch.
    destruct (Z.testbit z 0), (Z.testbit z 1), (Z.testbit z 2), (Z.testbit z 3); reflexivity.
Qed.
Lemma classify_fields again z l :
  take_step 18 (stage3 again z l (controls z l)) = stage4 again z l (result z l).
Proof.
  unfold stage4, result, controls.
  destruct again, (bad_pte z), (encoded z), (mismatch z l), l; reflexivity.
Qed.
Lemma payload_fields again z l : 0 <= z < 2^32 ->
  final_step (take_step 19 (stage4 again z l (result z l))) = Sret (solution z l).
Proof.
  intro Hz. transitivity (@Sret IFF TrsFail (frame (inputs z l ++ widened z ++ fields z ++ controls z l ++
    result z l ++ payload (z mod 2^64)))).
  - destruct again; reflexivity.
  - rewrite Z.mod_small by lia. reflexivity.
Qed.

(* Reassociate the native evaluator's failure-resume matches. The last
   item keeps the original failure behavior. *)
Fixpoint linear (items:@VModuleItems vid) (s:IFF) :=
  match items with
  | VModuleItemsOne last => one last s
  | VModuleItemsCons a rest =>
    linear rest (match one a s with Sret t => t | Fail _ => s end)
  end.
Lemma linear_ok items s :
  trsVModuleItems generated_decls fmapEmpty HMapEmpty fmapEmpty items s = linear items s.
Proof.
  revert s. induction items; intro s; [reflexivity|].
  cbn [linear trsVModuleItems]. unfold one.
  destruct (trsVModuleItem _ _ _ _ _ s); apply IHitems.
Qed.
Local Opaque one.
Fixpoint skip_decl (n:nat) (items:@VModuleItems vid) := match n, items with S k, VModuleItemsCons _ rest => skip_decl k rest | _,_ => items end.
Lemma decomposition s :
  linear (skip_decl 9 body) (frame s) = final_step (take_step 19 (take_step 18
    (ctl_step (read_bits (take_step 9 (frame s)))))).
Proof. reflexivity. Qed.
Local Transparent one.
Lemma linear_decl a rest s : one a s = Sret s -> linear (VModuleItemsCons a rest) s = linear rest s.
Proof. intro E. cbn [linear]. rewrite E. reflexivity. Qed.
Lemma skip_ok s : linear body (frame s) = linear (skip_decl 9 body) (frame s).
Proof. unfold body, generated_module. do 9 (rewrite linear_decl by reflexivity). reflexivity. Qed.
Lemma native_pass again z l : 0 <= z < 2^32 ->
  generated_evaluator (stage0 again z l) = Sret (solution z l).
Proof.
  intro Hz.
  change (trsVModuleItems generated_decls fmapEmpty HMapEmpty fmapEmpty body (stage0 again z l)
          = Sret (solution z l)).
  rewrite linear_ok. unfold stage0. rewrite skip_ok, decomposition. fold (stage0 again z l).
  rewrite step9, read_fields, control_fields, classify_fields, payload_fields by assumption.
  reflexivity.
Qed.

Lemma exact_lfp z l snap : 0 <= z < 2^32 ->
  LFP (hupds (hfilter generated_inputs (stim z l)) HMapEmpty, HMapEmpty)
      generated_evaluator snap <-> snap = solution z l.
Proof.
  intro Hz.
  change (LFP (stage0 false z l) generated_evaluator snap <-> snap = solution z l).
  pose proof (native_pass false z l Hz) as first.
  pose proof (native_pass true z l Hz) as stable.
  change (generated_evaluator (solution z l) = Sret (solution z l)) in stable.
  split.
  - intros [steps fixed].
    assert (H : snap = stage0 false z l \/ snap = solution z l).
    { clear fixed. induction steps as [|s t prev IH Ht].
      - now left.
      - right. destruct IH as [-> | ->]; congruence. }
    destruct H as [-> | ->]; congruence.
  - intro E. subst snap. split.
    + eapply chain_step; [apply chain_bottom|exact first].
    + exact stable.
Qed.

Lemma flag_bounds b : 0 <= Z.b2z b < 2^1.
Proof. destruct b; cbn; lia. Qed.
Lemma solution_defined z l : 0 <= z < 2^32 ->
  generated_defined generated_signal_fields (fst (solution z l)).
Proof.
  intros Hz id wid H.
  cbn [generated_signal_fields In] in H.
  repeat (destruct H as [H|H]; [inversion H; subst id wid|]); try contradiction.
  all: eexists; split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|].
  all: first [apply flag_bounds | exact Hz | apply (bitSlice_bounds 10 30) |
              apply (bitSlice_bounds 0 8) | change (0 <= z < 2^64); lia].
Qed.

Theorem pte_cycle_exact z l snap : 0 <= z < 2^32 ->
  (generated_cycle (stim z l) HMapEmpty snap <-> snap = solution z l).
Proof.
  intro Hz. unfold generated_cycle. rewrite exact_lfp by assumption.
  split; [intros [H _]; exact H | intros ->; split; [reflexivity|now apply solution_defined]].
Qed.

Inductive Kind := Invalid | Table | Leaf.
Definition pins (snap:IFF) kind page permissions :=
  let ' (f,p,t) := match kind with
                  | Invalid => (true,false,false)
                  | Table => (false,true,false)
                  | Leaf => (false,false,true) end in
  sfind fault (fst snap) = Sret (flag f) /\
  sfind pointer (fst snap) = Sret (flag p) /\
  sfind leaf (fst snap) = Sret (flag t) /\
  sfind ppn (fst snap) = Sret (vector page 20) /\
  sfind perm (fst snap) = Sret (vector permissions 8).
Definition dut_kind z l :=
  if bad_pte z then Invalid
  else if encoded z then if mismatch z l then Invalid else Leaf
  else if l then Table else Invalid.

Theorem pte_all_inputs z l : 0 <= z < 2^32 ->
  exists snap, generated_cycle (stim z l) HMapEmpty snap /\
    pins snap (dut_kind z l) (bitSlice z 10 30) (bitSlice z 0 8).
Proof.
  intro Hz. exists (solution z l). split.
  - now apply pte_cycle_exact.
  - unfold solution, result, controls, dut_kind.
    destruct (bad_pte z), (encoded z), (mismatch z l), l; repeat split; reflexivity.
Qed.

(* Structural walk result before access permissions and A/D checks on leaves.
   For pointers, U, A and D must all be clear. *)
Definition pointer_reserved z := Z.testbit z 4 || Z.testbit z 6 || Z.testbit z 7.
Definition sv32_kind z (top:bool) :=
  if Z.testbit z 0 then
    if negb (Z.testbit z 1) && Z.testbit z 2 then Invalid
    else if Z.testbit z 1 || Z.testbit z 3 then
           if top && negb (bitSlice z 10 20 =? 0) then Invalid else Leaf
         else if top && negb (pointer_reserved z) then Table else Invalid
  else Invalid.

Lemma pointer_gap z l :
  sv32_kind z l =
  match dut_kind z l with Table => if pointer_reserved z then Invalid else Table | k => k end.
Proof.
  unfold sv32_kind, dut_kind, bad_pte, encoded, mismatch.
  destruct (Z.testbit z 0), (negb (Z.testbit z 1) && Z.testbit z 2),
           (Z.testbit z 1 || Z.testbit z 3), l, (pointer_reserved z),
           (bitSlice z 10 20 =? 0); reflexivity.
Qed.

Theorem sv32_pte_refinement z l snap :
  0 <= z < 2^30 ->
  (dut_kind z l = Table -> pointer_reserved z = false) ->
  generated_cycle (stim z l) HMapEmpty snap ->
  pins snap (sv32_kind z l) (z / 2^10) (z mod 2^8).
Proof.
  intros Hz validptr cycle. assert (H32: 0 <= z < 2^32) by lia.
  destruct (pte_all_inputs z l H32) as (s & C & outputs_ok).
  apply (pte_cycle_exact _ _ _ H32) in cycle, C. subst snap s.
  rewrite pointer_gap. rewrite !bitSlice_alt in outputs_ok by lia.
  unfold bitSlice' in outputs_ok.
  rewrite Z.div_1_r in outputs_ok.
  rewrite (Z.mod_small (z / 2^10) (2^(30-10))) in outputs_ok by
    (split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia).
  destruct (dut_kind z l); try exact outputs_ok.
  rewrite (validptr eq_refl). exact outputs_ok.
Qed.

(* Concrete witnesses derived from generated_cycle, including its chain and
   all signal widths. Neither witness assumes the refinement preconditions. *)
Example reserved_pointer_witness :
  exists snap, generated_cycle (stim 17 true) HMapEmpty snap /\
    pins snap Table 0 17 /\ sv32_kind 17 true = Invalid.
Proof.
  destruct (pte_all_inputs 17 true ltac:(lia)) as (s & C & H).
  exists s. split; [exact C|]. split; [exact H|reflexivity].
Qed.

Example ppn_truncation_witness :
  exists snap, generated_cycle (stim 1073741891 false) HMapEmpty snap /\
    pins snap Leaf 0 67 /\ 1073741891 / 2^10 = 1048576.
Proof.
  destruct (pte_all_inputs 1073741891 false ltac:(lia)) as (s & C & H).
  exists s. split; [exact C|]. split; [exact H|reflexivity].
Qed.
