From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero.
Module Rs2Bank.
Import ReadZero Bus Select LoadLogic.
(* The checker injects the DUT's second operand into one of 31 writable
   rows. The reference then selects from those rows with its own rs2. *)
Record entry := Entry { compare_dut : link; forwarded : link; old : link; updated : link;
                         compare_ref : link; selected : link }.
Definition expression (xs : list entry) :=
  match xs with [] => RV.lit 32 0 | r::_ => op (selected r) end.
Definition equal n k := test (RV.lit 5 n) (node k).
Definition choice k f g := VExprCond (node k) f g.
Definition wired r n prev :=
  0 < n < 32 /\ atwidth (old r) 32 /\
  drives (compare_dut r) 1 (equal n 104682) /\
  drives (forwarded r) 32 (choice (id (compare_dut r)) (node 104732) (op (old r))) /\
  drives (updated r) 32 (choice 100689 (op (forwarded r)) (op (old r))) /\
  drives (compare_ref r) 1 (equal n 214502) /\
  drives (selected r) 32 (choice (id (compare_ref r)) (op (updated r)) prev).
Fixpoint chain xs :=
  match xs with
  | [] => True
  | r::ys => wired r (Z.of_nat (List.length xs)) (expression ys) /\ chain ys
  end.
Section Run.
Variables d st : State.
Hypothesis H : observed d st.
Local Notation G := (good d st 32).
Local Notation B := (PhysicalGuard.read d st).
Lemma compare k n x l :
  drives l 1 (equal n k) -> 0 < n < 32 -> 0 <= x < 32 ->
  rd d st k = value 5 x -> B (id l) (n =? x).
Proof.
  intros T N X A. apply (compute _ _ H _ _ _ _ _ _ T).
  unfold equal,test,ev,node,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold rd in A. rewrite A.
  change (value 1 (Z.land ((Z.b2z ((n mod 2^5) =? (x mod 2^5)) mod 2) mod 2) 1)
          = value 1 (Z.b2z (n =? x))).
  rewrite (Z.mod_small n (2^5) ltac:(lia)), (Z.mod_small x (2^5) X).
  destruct (n =? x);reflexivity.
Qed.
Variables a data : Z.
Hypotheses (Range : 0 <= a < 32)
  (Addr : rd d st 104682 = value 5 a)
  (Ref : rd d st 214502 = value 5 a)
  (Uses : B 100689 true)
  (Data : G (node 104732) data)
  (Zero : a=0 -> data=0).
Lemma advance r n prev x :
  wired r n prev -> G prev x ->
  G (op (selected r)) (if n =? a then data else x).
Proof.
  intros (N & V & D & X & U & R & S) T.
  destruct (typed _ _ H _ _ _ _ V) as [Y [y [Q P]]].
  assert (Old : G (op (old r)) y) by exact (conj Q (eq_trans Y P)).
  pose proof (compare _ _ _ _ D N Range Addr) as C.
  pose proof (compare _ _ _ _ R N Range Ref) as F.
  pose proof (mux _ _ H _ _ _ 32 _ _ _ _ _ _ X ltac:(lia) C Data Old) as Forward.
  pose proof (mux _ _ H _ _ _ 32 _ _ _ _ _ _ U ltac:(lia) Uses Forward Old) as Updated.
  pose proof (mux _ _ H _ _ _ 32 _ _ _ _ _ _ S ltac:(lia) F Updated T) as Out.
  destruct (n =? a);exact Out.
Qed.
Lemma inject xs : chain xs ->
  G (expression xs) (if a <=? Z.of_nat (List.length xs) then data else 0).
Proof.
  induction xs as [|r ys IH].
  - intro. change (G (RV.lit 32 0) (if a <=? 0 then data else 0)).
    destruct (a <=? 0) eqn:E;[apply Z.leb_le in E;rewrite Zero by lia|];split;[lia|reflexivity|lia|reflexivity].
  - intros [R C]. pose proof (advance _ _ _ _ R (IH C)) as T.
    cbn [List.length] in T |- *. rewrite Nat2Z.inj_succ in T |- *.
    replace (if a <=? Z.succ (Z.of_nat (List.length ys)) then data else 0)
      with (if Z.succ (Z.of_nat (List.length ys)) =? a then data else
        if a <=? Z.of_nat (List.length ys) then data else 0); [exact T|].
    destruct (_ =? _) eqn:E; [apply Z.eqb_eq in E|apply Z.eqb_neq in E];
      repeat match goal with |- context [if ?x <=? ?y then _ else _] =>
        let Q := fresh in destruct (x <=? y) eqn:Q; [apply Z.leb_le in Q|apply Z.leb_gt in Q] end;lia.
Qed.
End Run.
End Rs2Bank.
