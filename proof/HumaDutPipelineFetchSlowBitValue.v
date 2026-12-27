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
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutStq HumaDutRobFlags
  HumaDutReclaim HumaDutReadRoute.
From Huma Require Import HumaDutPtwNext HumaDutEdge HumaDutEdgeRetire HumaDutReadZero
  HumaDutPc HumaDutRetire.
From Huma Require HumaWalkChecker.
Import ReadZero LoadLogic PtwNext.
From Huma Require Import HumaDutReadRoute HumaDutArbBus HumaDutReadTree.
From Huma Require Import HumaDutPtwNextThreshold HumaDutPtwNextAddress HumaDutMatchFtqLogic.
From Huma Require Import HumaDutPtwNextSelect.
From Huma Require Import HumaDutStqWrite.
From Huma Require Import HumaDutPtwNextPacked HumaDutPtwNextSelectCheck
  HumaDutWalkNextBarePhase HumaDutWalkNextBareIdle HumaDutPtwNextLookupRecords.
From Huma Require Import HumaDutPtwNextPpn HumaDutPtwNextResult HumaDutPtwNextPayload
  HumaDutPtwNextAligned HumaDutPtwNextObserved HumaDutPtwNextKeep HumaDutPtwNextValid
  HumaDutPtwNextPage HumaDutPtwNextDirect.
From Huma Require HumaWalkChecker.
From Huma Require Import HumaDutCsrIrq HumaDutPtwNextTranslated.
From Huma Require Import HumaDutPtwNextCanonical HumaDutSelect HumaDutPtwNextReady.
From Huma Require Import HumaDutPtwNextBypass.
From Huma Require Import HumaDutPipelineFetchSlowPath.
Import PipelineFetchSlowPath.
From Huma Require Import HumaDutPipelineFetchSlowBits.
Module PipelineFetchSlowBitValue.
Import PipelineFetchSlowBits.
Import ArbBus StqWrite.
Definition scale := VExprBinOp VBinMul (sign (RV.num 10))
   (sign (join 32 1 (RV.lit 31 0) (node 271562))).
Definition amount := VExprBinOp VBinAdd (sign (RV.num 12)) (sign (node 160076)).
Lemma threshold :
  row_at cells 14 330=Some (assignment 160076 32 scale) /\
  row_at cells 58 138=Some (assignment 160077 32 amount).
Proof. vm_compute;split;reflexivity. Qed.
Section Logic.
Variables d st:State.
Hypothesis H:observed d st.
Lemma scaled : rd d st 160076=value 32 (if level st then 10 else 0).
Proof.
  pose proof (tap_bit d st H 271562 874 310 ltac:(vm_compute;auto)) as A.
  change (ev d st (node 271562)=value 1 (Z.b2z (level st))) in A.
  apply (compute _ _ H _ _ _ _ _ _ (proj1 threshold)).
  unfold ev,RV.resize,RV.cast,scale,sign,join,node. unfold RV.cast. cbn [evalExpr].
  unfold ev,node in A. cbn [evalExpr] in A. rewrite A. destruct (level st);reflexivity.
Qed.
Lemma size : rd d st 160077=value 32 (if level st then 22 else 12).
Proof.
  pose proof scaled as A. apply (compute _ _ H _ _ _ _ _ _ (proj2 threshold)).
  unfold ev,RV.resize,RV.cast,amount,sign,node. cbn [evalExpr].
  unfold rd in A. rewrite A. destruct (level st);reflexivity.
Qed.
Lemma select_bit n k p q : (n<10)%nat -> row_at cells p q=Some (assignment k 1 (compare n)) ->
  PhysicalGuard.read d st k (level st).
Proof.
  intros N C. pose proof size as A. apply (compute _ _ H _ _ _ _ _ _ C).
  unfold ev,RV.resize,RV.cast,compare,sign,node. cbn [evalExpr]. unfold rd in A. rewrite A.
  do 10 (destruct n;[destruct (level st);reflexivity|]);lia.
Qed.
Hypotheses (U:routed d st) (C:controls st) (M:flag st 160024=true) (F:flag st 160041=false).
Lemma lane_value n:(n<10)%nat -> word st (out (port n))=low n st.
Proof.
 intro N.
 destruct C as (A81&A82&A83&A114&A23&Ap&A37).
 pose proof (tap_bit _ _ H 160023 124 355 ltac:(vm_compute;auto)) as C160023. rewrite A23 in C160023.
 pose proof (tap_bit _ _ H 159374 119 291 ltac:(vm_compute;auto)) as C159374. rewrite A37 in C159374.
 pose proof (RobFlags.bit_at _ _ H request ltac:(vm_compute;repeat constructor;discriminate)) as C330097. rewrite Ap in C330097.
 change (ev d st (tap_expr 1 request)=value 1 1) in C330097.
 pose proof (tap_bit _ _ H 160024 115 401 ltac:(vm_compute;auto)) as C160024.
 rewrite M in C160024.
 pose proof (tap_bit d st H 160041 122 282 ltac:(vm_compute;auto)) as Fail. rewrite F in Fail.
 destruct (valid_lane _ N) as (_&D&E&G&T&X&Y&Z&R&W&L0&L1&L2&L3&L4).
 pose proof (LoadLogic.mux d st H _ _ _ _ _ _ _ _ _ _ T ltac:(lia) (select_bit _ _ _ _ N D)
   (good_tap _ _ H 1 _ ltac:(lia) E) (good_tap _ _ H 1 _ ltac:(lia) G)) as V.
 pose proof (PtwAddress.inactive d st H U _ _ _ _ _ _ _ _ _ X ltac:(lia) L0 Fail V) as V1.
 pose proof (chosen _ _ H U _ _ _ _ _ _ _ _ _ Y L1 ltac:(lia) C160024 V1) as V2.
 pose proof (chosen _ _ H U _ _ _ _ _ _ _ _ _ Z L2 ltac:(lia) C159374 V2) as V3.
 pose proof (chosen _ _ H U _ _ _ _ _ _ _ _ _ R L3 ltac:(lia) C330097 V3) as V4.
 exact (MatchFtqBus.same _ _ _ _ _ (PtwAddress.inactive d st H U _ _ _ _ _ _ _ _ _ W ltac:(lia) L4 C160023 V4)).
Qed.
Lemma lower:cut (val st packet) 12 10 =
 if level st then cut (word st 158937) 0 10 else cut (word st 271561) 0 10.
Proof.
 apply (PtwPpn.equal _ _ 10 ltac:(lia));[exact (bitSlice_bounds 12 22 _)|destruct (level st);exact (bitSlice_bounds 0 10 _)|].
 intros i N. set (n:=Z.to_nat i). assert (B:(n<10)%nat) by (unfold n;lia).
 assert (E:i=Z.of_nat n) by (unfold n;lia). rewrite E,WalkPhase.nested by lia.
 pose proof (ArbBus.slice d st packet (12+Z.of_nat n) 1 _ H (proj1 cert) ltac:(lia) ltac:(lia)
    ltac:(change (12+Z.of_nat n+1<=32);lia) (proj1 (valid_lane _ B))) as X.
 change (cut (val st packet) (12+Z.of_nat n) 1 = word st (out (port n))) in X.
 rewrite X,(lane_value n B). unfold low. destruct (level st);rewrite WalkPhase.nested by lia;reflexivity.
Qed.
End Logic.

End PipelineFetchSlowBitValue.
