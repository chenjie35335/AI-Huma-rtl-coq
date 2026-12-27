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
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutUValue.
From Huma Require Import HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutExMul HumaDutExMulMask HumaDutExMulWinner.
From Huma Require Import HumaDutExAluArb HumaDutRobDoneGrant HumaDutExMulResult HumaDutStatusBits HumaDutCsrIrq.
From Huma Require Import HumaDutCsrPathResult HumaDutCsrNormalRequest HumaDutCsrNormalBuffer.
Module PipelineSeipReadPins.

Import ExMulWinner StatusBits.
Import ExMulMask.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation B := (PhysicalGuard.read d st).
Import Select.
Hypothesis C:flag st 52768=true.
Lemma read_enable:CsrNormalBuffer.issue st=false -> flag st 53424=true.
Proof.
 rewrite (CsrNormalRequest.enable _ _ H),C,andb_true_l. unfold CsrNormalRequest.permits.
 intro W. apply orb_false_iff in W as [F _].
 pose proof (CsrIrq.lor _ _ H 53414 26 33 53412 53413 _ _ ltac:(vm_compute;reflexivity)
    (CsrNormalRequest.compare _ _ H 53412 597 1 ltac:(vm_compute;reflexivity) ltac:(lia))
    (CsrNormalRequest.compare _ _ H 53413 598 5 ltac:(vm_compute;reflexivity) ltac:(lia))) as Y.
 rewrite F in Y.
 pose proof (RobGrant.logical_not d st H 53421 93 131 53414 _ ltac:(vm_compute;reflexivity) Y) as Z.
 pose proof (CsrIrq.lor _ _ H 53423 103 1121 53421 53422 _ _ ltac:(vm_compute;reflexivity)
    Z (tap_bit _ _ H 53422 25 1057 ltac:(vm_compute;auto))) as X.
 pose proof (CsrIrq.land _ _ H 53424 296 937 52768 53423 _ _ ltac:(vm_compute;reflexivity)
   (tap_bit _ _ H 52768 296 94 ltac:(vm_compute;auto)) X) as U.
 rewrite C in U. exact (ReadRoute.bit_value _ _ _ _ U).
Qed.
Lemma address:CsrNormalBuffer.idx st=word st 236238.
Proof.
  assert (Z0:good d st 12 (RV.lit 12 0) 0) by (split;[lia|reflexivity]).
  pose proof (tap_bit _ _ H 52768 296 94 ltac:(vm_compute;auto)) as V. rewrite C in V.
  destruct (mux d st H 53425 296 938 12 52768 (node 236238) (RV.lit 12 0) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) V (PhysicalPc.get _ _ H 236238 12 849 266 ltac:(vm_compute;auto)) Z0) as [_ P].
  change (rd d st 53425 = value 12 (word st 236238)) in P.
  rewrite (proj1 (typed _ _ H 296 938 53425 12 ltac:(vm_compute;auto))) in P.
  unfold CsrNormalBuffer.idx,word. now rewrite P.
Qed.

Hypothesis A : flag st 52753=false.
Hypothesis M : flag st 56672=false.
Lemma data:flag st 53424=true -> flag st 53436=true /\ word st 53437=word st 57202.
Proof.
 intro R0. pose proof (CsrPathResult.granted _ _ H C A M) as P.
 assert (U:B 53202 true).
 { apply (Frame.compute _ _ H 53202 1 352 180
        (VExprUniOp VUniOr (join 3 2 (VExprPriSelectConstRange (node 53194)
           (RV.num 2) (RV.num 2)) (RV.lit 2 0))) 1 ltac:(vm_compute;reflexivity)).
   unfold ev,node,join,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in P. rewrite P. reflexivity. }
 assert (D:flag st 53436=true).
 { rewrite (ArbInteger.exact_select d st H 53436). change (flag st 53202 && flag st 53424 = true).
   now rewrite (ReadRoute.bit_value _ _ _ _ U),R0. }
 split;[exact D|]. pose proof (ArbExec.path d st ExMulResult.lane0
    (ArbExec.Route (ArbExec.packed 53201 380 774 146) (L 53437 382 261) (L 53436 355 257)
      ArbExec.bypass (ArbExec.packed 53201 380 774 160))
    H ltac:(vm_compute;repeat constructor;discriminate)) as Q.
 change (word st 53437 = if flag st 53436 then word st 57202 else field (word st 53201) 160 32) in Q.
 now rewrite D in Q.
Qed.
End Run.
End PipelineSeipReadPins.
