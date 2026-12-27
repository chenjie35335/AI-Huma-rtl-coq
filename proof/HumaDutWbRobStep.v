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
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutArbResults.
From Huma Require Import HumaDutWbRob HumaDutWbRobSelect HumaDutWbRobLine HumaDutWbRobMask
  HumaDutLoadAddress.
Module WbRobStep.
Import WbRob WbRobMask Select.
Local Notation net := (row_at cells).
Definition ready src :=
  match src with Start q => atwidth (pending_q q) 3 /\ four net (flags q)
  | Next l => atwidth l 7 end.
Lemma high x y : 0<=x<8 -> 0<=y<16 -> bitSlice (parts x y 3 4) 4 7 = x.
Proof.
  intros X Y. unfold parts,bitSlice.
  rewrite (Z.mod_small x (2^3) X),(Z.mod_small y (2^4) Y),Z.shiftr_lor.
  rewrite Z.shiftr_shiftl_l by lia. rewrite Z.sub_diag,Z.shiftl_0_r.
  rewrite Z.shiftr_div_pow2 by lia. rewrite (Z.div_small y (2^4) Y),Z.lor_0_r.
  change (Z.land x (Z.ones 3) = x). rewrite Z.land_ones by lia. apply Z.mod_small. exact X.
Qed.
Lemma selector_width w n : In w winners -> (n<128)%nat ->
  located (ReadZero.page (WbRobLine.pulse (WbRobLine.line (WbRobSelect.paths w) (index n))))
    (idx (WbRobLine.pulse (WbRobLine.line (WbRobSelect.paths w) (index n)))) (sel w n) 1.
Proof.
  intros W N. pose proof (proj1 (Forall_forall _ _) WbRobSelect.checked w W) as T.
  exact (width_of _ _ _ (proj2 (WbRobLine.entry _ (index n) _ T ltac:(unfold index;lia)))).
Qed.
Lemma mask_drive k : (k<6)%nat ->
  drives (mask k) 3 (VExprUniOp VUniNeg (RV.resize 3 (RV.lit 3 1))).
Proof. do 6 (destruct k;[intro;vm_compute;reflexivity|]). lia. Qed.
Section Frame.
Variables d st : State.
Hypothesis H : observed d st.
Local Notation G := (good d st).
Lemma lower y : four net y -> exists v, G 4 (nibble y) v.
Proof.
  intros (A & B & C & D).
  pose proof (LoadAddress.combine d st 1 1 (op (a y)) (op (b y)) _ _ ltac:(lia) ltac:(lia)
    (PhysicalPc.get d st H _ _ _ _ A) (PhysicalPc.get d st H _ _ _ _ B)) as X.
  pose proof (LoadAddress.combine d st 1 1 (op (c y)) (op (e y)) _ _ ltac:(lia) ltac:(lia)
    (PhysicalPc.get d st H _ _ _ _ C) (PhysicalPc.get d st H _ _ _ _ D)) as Y.
  eexists. exact (LoadAddress.combine d st 2 2 _ _ _ _ ltac:(lia) ltac:(lia) X Y).
Qed.
Lemma joined x y v : G 3 (op x) v -> four net y ->
  exists q, G 7 (union x y) q /\ bitSlice q 4 7 = v.
Proof.
  intros X T. destruct (lower _ T) as [w Y].
  eexists. split;[exact (LoadAddress.combine d st 3 4 _ _ _ _ ltac:(lia) ltac:(lia) X Y)|].
  exact (high _ _ (proj1 X) (proj1 Y)).
Qed.
Lemma previous src : ready src ->
  G 3 (upper src) (pending st src) /\
  exists q, G 7 (whole src) q /\ bitSlice q 4 7 = pending st src.
Proof.
  destruct src as [q|l].
  - intros [T F]. pose proof (PhysicalPc.get _ _ H _ _ _ _ T) as V.
    split; [exact V|exact (joined _ _ _ V F)].
  - intro T. split.
    + exact (good_tap d st H 3 (t l 7 4) ltac:(lia) ltac:(split;[exact T|cbn;lia])).
    + exists (word st (id l)). split; [exact (PhysicalPc.get _ _ H _ _ _ _ T)|reflexivity].
Qed.
Lemma clear src k l :
  eqn_at net l 3 (masked src k) -> (k<6)%nat ->
  G 3 (upper src) (pending st src) ->
  G 3 (op l) (Z.land (pending st src) 6).
Proof.
  intros D K [X A].
  assert (T: rd d st (id (mask k)) = value 3 6).
  { apply (compute d st H _ _ _ _ _ _ (mask_drive _ K)). reflexivity. }
  set (v:=pending st src) in *. change (0<=v<8) in X.
  split.
  - assert (K8 : v=Z.of_nat (Z.to_nat v)) by lia.
    assert (N : (Z.to_nat v<8)%nat) by lia.
    rewrite K8. remember (Z.to_nat v) as i. do 8 (destruct i;[cbn;lia|]). lia.
  - apply (compute d st H _ _ _ _ _ _ D).
    unfold ev,masked,op,node,RV.resize,RV.cast. cbn [evalExpr sfbits].
    unfold ev in A. unfold rd in T. rewrite A,T.
    assert (K8 : v=Z.of_nat (Z.to_nat v)) by lia.
    assert (N : (Z.to_nat v<8)%nat) by lia.
    rewrite K8. remember (Z.to_nat v) as i. do 8 (destruct i;[reflexivity|]). lia.
Qed.
Lemma step n k w src s :
  path net n k w src s -> In w winners -> (n<128)%nat -> (k<6)%nat -> ready src ->
  ready (Next (out s)) /\ pending st (Next (out s)) =
    if flag st (sel w n) then Z.land (pending st src) 6 else pending st src.
Proof.
  intros (M & F & D) W N K R. pose proof (width_of _ _ _ D) as T.
  split; [exact T|].
  destruct (previous _ R) as [A [x [X E]]].
  destruct (joined _ _ _ (clear _ _ _ M K A) F) as [y [Y J]].
  pose proof (tap_bit d st H _ _ _ (selector_width _ _ W N)) as B.
  destruct (LoadLogic.mux d st H _ _ _ 7 _ _ _ _ _ _ D ltac:(lia) B Y X) as [_ V].
  change (rd d st (id (out s)) = value 7 (if flag st (sel w n) then y else x)) in V.
  rewrite (proj1 (typed _ _ H _ _ _ _ T)) in V.
  cbn [pending]. unfold word at 1. rewrite V. destruct (flag st (sel w n));assumption.
Qed.
End Frame.
End WbRobStep.
