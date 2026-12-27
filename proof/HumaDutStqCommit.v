From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutEdge HumaDutCapture
  HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2 HumaDutSlotsBank3
  HumaDutSlotsBank4 HumaDutCapture2 HumaStore.
Import Capture.
From Huma Require Import HumaDutStq HumaDutStqLanes HumaDutStqPack HumaDutStqArray.
Import Stq StqPack StqArray.
From Huma Require Import HumaDutStqRead HumaDutStqPorts0 HumaDutStqPorts1.
From Huma Require Import HumaDutStqTrace HumaDutNpc HumaDutEdgeRetire.
Import StqTrace.
Module StqCommit.
Record decode := Decode {
  simple : pin; atomic : pin; not_lr : pin; modifies : pin; writes : pin; candidate : pin;
  gates : list (pin*pin) }.
(* The first two qualifications are the cursor comparison and WBD.
   Each earlier lane adds two qualifications for prefix acceptance. *)
Fixpoint chain (a out:pin) gs :=
  match gs with
  | [] => id a = id out
  | (b,c)::rest => at_pin b 1 /\ drives c 1 (VExprBinOp VBinLAnd (ref a) (ref b)) /\ chain c out rest
  end.
Definition valid_bit i := Tap 58583 8 (Some (Z.of_nat i)) 296 549.
Definition cert i t :=
  proper 1 (valid_bit i) /\ proper 5 (Npc.rob i 0) /\ proper 5 (Npc.rob i 68) /\
  drives (simple t) 1 (Npc.eq_type i 6) /\ drives (atomic t) 1 (Npc.eq_type i 18) /\
  drives (not_lr t) 1 (VExprBinOp VBinNEq (tap_expr 5 (Npc.rob i 68)) (RV.lit 5 2)) /\
  drives (modifies t) 1 (VExprBinOp VBinLAnd (ref (atomic t)) (ref (not_lr t))) /\
  drives (writes t) 1 (Npc.either (id (simple t)) (id (modifies t))) /\
  drives (candidate t) 1 (VExprBinOp VBinLAnd (tap_expr 1 (valid_bit i)) (ref (writes t))) /\
  chain (candidate t) (accept (lane i)) (gates t).
Definition ready st t := forallb (fun bc => LoadLogic.flag st (id (fst bc))) (gates t).
Definition rob_store st i := is_store (Lane (EdgeRetire.rob_valid st i =? 1)
  (Npc.ty st i) (pick st 5 (Npc.rob i 68)) (qid st i)).
Section Run.
Variables d st : State.
Hypothesis H : observed d st.
Local Notation B := (PhysicalGuard.read d st).
Lemma fold_chain a out gs x :
  chain a out gs -> B (id a) x ->
  B (id out) (x && forallb (fun bc => LoadLogic.flag st (id (fst bc))) gs).
Proof.
  revert a x. induction gs as [|[b c] rest IH];intros a x C X.
  - cbn [chain] in C. cbn [forallb]. now rewrite andb_true_r,<- C.
  - destruct C as [Y [Z R]]. cbn [forallb fst]. rewrite andb_assoc.
    exact (IH c _ R (conjunction _ _ H _ _ _ _ _ Z X (LoadLogic.tap_bit _ _ H _ _ _ Y))).
Qed.
Lemma decode_rob i t : cert i t -> B (id (candidate t)) (rob_store st i).
Proof.
  intros (P & T & A & S & M & LR & J & K & C & _).
  pose proof (Npc.tests _ _ H _ _ _ _ 6 T ltac:(lia) S) as X.
  pose proof (Npc.tests _ _ H _ _ _ _ 18 T ltac:(lia) M) as Y.
  assert (N : B (id (not_lr t)) (negb (pick st 5 (Npc.rob i 68) =? 2))).
  { destruct (good_tap _ _ H 5 _ ltac:(lia) A) as [D E].
    apply (compute _ _ H _ _ _ _ _ _ LR).
    unfold ev,RV.resize,RV.cast in *. cbn [evalExpr]. rewrite E.
    set (a:=pick st 5 (Npc.rob i 68)).
    change (value 1 (Z.land ((Z.b2z (negb (a mod 2^5 =? 2)) mod 2^1) mod 2^1) 1)
      = value 1 (Z.b2z (negb (a =? 2)))).
    rewrite (Z.mod_small a _ D). destruct (a =? 2);reflexivity. }
  pose proof (conjunction _ _ H _ _ _ _ _ J Y N) as R.
  pose proof (proj2 (Npc.either_ok _ _ H _ _ _ _ _ _ _ K X R)) as W.
  destruct (good_tap _ _ H 1 _ ltac:(lia) P) as [D E].
  change (0 <= EdgeRetire.rob_valid st i < 2) in D.
  change (ev d st (tap_expr 1 (valid_bit i)) = value 1 (EdgeRetire.rob_valid st i)) in E.
  apply (compute _ _ H _ _ _ _ _ _ C).
  unfold ev,ref,node,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in E. unfold rd in W.
  rewrite E,W. unfold rob_store,is_store. cbn [retire kind amo].
  destruct (EdgeRetire.rob_valid st i =? 1) eqn:F;
    [apply Z.eqb_eq in F|apply Z.eqb_neq in F;assert (G:EdgeRetire.rob_valid st i=0) by lia];
    try rewrite G;try rewrite F;
    destruct (Npc.ty st i =? 6),(Npc.ty st i =? 18),(pick st 5 (Npc.rob i 68) =? 2);reflexivity.
Qed.
Lemma cm_value i t : (i < 8)%nat -> cert i t -> cm st (lane i) = (rob_store st i && ready st t).
Proof.
  intros N C. pose proof (decode_rob _ _ C) as R.
  destruct C as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Ch).
  pose proof (fold_chain _ _ _ _ Ch R) as V.
  destruct (StqLanes.checked i N) as [_ [D _]].
  pose proof (LoadLogic.tap_bit _ _ H _ _ _ D) as A.
  change (PhysicalGuard.read d st (id (accept (lane i))) (cm st (lane i))) in A.
  unfold PhysicalGuard.read in A,V. rewrite A in V. fold (ready st t) in V.
  destruct (cm st (lane i)),(rob_store st i && ready st t);try reflexivity;discriminate V.
Qed.
End Run.
End StqCommit.
