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
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge
 HumaDutEdgeRetire HumaDutReadLanes HumaDutRobDoneBase HumaDutTrapAgreement.
Import Bus LoadLogic ReadZero Pack Select.
From Huma Require Import HumaDutStateNextPlan HumaDutStateNextBase HumaDutStateNextStep
 HumaDutCapture HumaDutCapture1 HumaDutDest HumaDutDestTrace HumaDutPrfBank HumaDutPrfPort
 HumaDutPrf HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory LatestVisibleWrite.
From Huma Require Import HumaDutStateNextCondition HumaDutStateNextHistory.
From Huma Require Import HumaDutStateNextTag HumaDutStateNextBundlePins HumaDutStateNextBundle HumaDutPc
 HumaDutStateNextRefine HumaDutStateNextOverwrite HumaDutStateNextCollision
 HumaDutArb HumaDutArbWriter HumaDutArbHistory HumaDutArbResults HumaDutArbReplay HumaDutPrfWriter.
From Huma Require Import HumaDutStateNextTimeline HumaDutStateNextVisible
 HumaDutWbRobSource HumaDutWbRobLatest HumaDutWbRobOwner HumaDutWbRobOrigin HumaDutWbRobRetained
 HumaDutRobDonePhysical HumaDutRobDoneCursor HumaDutRobDonePort HumaDutMatchDispatch.
From Huma Require Import HumaDutStateNextOwner HumaDutStateNextProducer HumaDutWbRobEdge
  HumaDutWbRobAlloc HumaDutWbRobTagTrace HumaDutRobFlags HumaDutRobDoneIndex HumaDutPriority.
From Huma Require Import HumaDutStateNextLocal HumaDutStateNextAge HumaDutStateNextInvariant
 HumaDutMatchDecodeBus HumaDutMatchLatch HumaDutMatchRename HumaDutMatchPipe
 HumaDutMatchExtract HumaDutMatchTree HumaDutMatchFtqLogic HumaDutStqWrite
 HumaDutWbRobEnqueue HumaDutWbRobOwned HumaDutWbRobDispatch HumaDutWbRobGeneration
 HumaDutWbRobHistory HumaDutWbRobOrdinary HumaDutRobDoneEnqueue HumaDutRobDoneRetention
 HumaDutRobDoneAllocation HumaDutRobDoneSurvivor HumaDutRobDoneHistory.
From Huma Require Import HumaDutWbRobMask HumaDutGprOrigin HumaDutGprOriginCert
 HumaDutGprOriginMatch HumaDutMatchDecode HumaDutTrapLogic HumaDutReadRoute.
From Huma Require Import HumaDutGprOriginCommit HumaDutSqNextReplay HumaDutSqNextDispatch
 HumaDutSqNextUpdate HumaDutSqNextAlloc HumaDutMatchPipeEdge HumaDutMatchRoutes HumaDutMatchPath
 HumaDutMatchMux HumaDutMatchReplay HumaDutWbRobRest HumaDutWbRobCapture HumaDutStq
 HumaDutStqProtocol HumaDutLoadHistory.
From Huma Require Import HumaDutSqNextControl HumaDutSqNextPermit HumaDutMemReadyPermit
 HumaDutStqFastTypeOpen HumaDutStqFastTypeScPath HumaDutReclaim HumaDutCsrIrq HumaDutSqNextPins
 HumaDutLoadAddress HumaDutArbBus HumaDutStqTrace HumaDutReadRoute.
From Huma Require Import HumaDutStqFastTypeScPrefix.
Module StqFastTypeScGrow.
Import StqFastTypeScPrefix.
Definition raw:=ReadZero.L 94785 114 1079.
Definition low l w n:=tap_expr n (t l w 0).
Definition up l w n :=join 64 n (low l w (64-n)) (RV.lit n 0).
Section Logic.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation G := (good d st).
Lemma least l w n : atwidth l w -> 0<n<=w -> w<2^32 ->
 G n (low l w n) (word st (id l) mod 2^n).
Proof.
 intros W N B.
 pose proof (good_tap d st H n (t l w 0) ltac:(lia) ltac:(split;[exact W|cbn [t offset size];lia])) as T.
 change (G n (low l w n) (StqWrite.cut (word st (id l)) 0 n)) in T.
 now rewrite StqWrite.cut_zero in T by lia.
Qed.
Lemma rising l w n : atwidth l w -> 0<n<64 -> 64<=w<2^32 ->
 G 64 (up l w n) (raised (word st (id l)) n).
Proof.
 intros W N B.
 pose proof (LoadAddress.combine d st (64-n) n _ (RV.lit n 0) _ 0 ltac:(lia) ltac:(lia)
   (least l w (64-n) W ltac:(lia) ltac:(lia)) ltac:(split;[split;[lia|apply Z.pow_pos_nonneg;lia]|reflexivity])) as V.
 replace (64-n+n) with 64 in V by lia. unfold raised,parts in *.
 rewrite Z.mod_mod in V by (apply Z.pow_nonzero;lia). exact V.
Qed.
Definition stage l w n := VExprBinOp VBinBOr (if w=?64 then op l else low l w 64) (up l w n).
Lemma step l w n k : atwidth l w -> 0<n<64 -> 64<=w<2^32 ->
 drives k 64 (stage l w n) ->
 word st (id k)=grow (word st (id l)) n.
Proof.
 intros W N B D.
 assert (U:G 64 (if w=?64 then op l else low l w 64) (word st (id l) mod 2^64)).
 { destruct (w=?64) eqn:E;[|apply least;auto;lia]. apply Z.eqb_eq in E;subst w.
   pose proof (PhysicalPc.get d st H _ _ _ _ W) as V. rewrite (Z.mod_small _ _ (proj1 V)). exact V. }
 destruct U as [X F]. destruct (rising _ _ _ W N B) as [Y J].
 assert (V:rd d st (id k)=value 64 (grow (word st (id l)) n)).
 { apply (compute d st H _ _ _ _ _ _ D).
   assert (E:forall a b:RV.expr, ev d st a = value 64 (word st (id l) mod 2^64) ->
     ev d st b = value 64 (raised (word st (id l)) n) ->
     ev d st (RV.resize 64 (VExprBinOp VBinBOr a b))=value 64 (grow (word st (id l)) n)).
   2:{ exact (E _ _ F J). }
   clear F J. intros a1 b1 F J. unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in F,J. rewrite F,J.
   set (a:=word st (id l) mod 2^64) in *. set (b:=raised (word st (id l)) n) in *.
   change (value 64 (Z.land (Z.lor (a mod 2^64 mod 2^64) (b mod 2^64 mod 2^64) mod 2^64 mod 2^64)
     (Z.ones 64))=value 64 (Z.lor a b mod 2^64)).
   rewrite Z.land_ones,!Z.mod_mod by lia. now rewrite (Z.mod_small _ _ X),(Z.mod_small _ _ Y). }
 rewrite (proj1 (typed d st H _ _ _ _ (width_of _ _ _ D))) in V. unfold word at 1. rewrite V. reflexivity.
Qed.
Lemma expand x l w n k : atwidth l w -> 0<n<64 -> 64<=w<2^32 ->
 drives k 64 (stage l w n) -> span x n (word st (id l)) ->
 span x (n+n) (word st (id k)).
Proof. intros W N B D S. rewrite (step _ _ _ _ W N B D). exact (double _ _ _ N S). Qed.
Theorem prefix : span (word st 94785) 64 (word st 94793).
Proof.
 pose proof (base (word st 94785)) as V0.
 pose proof (expand _ (ReadZero.L 94785 114 1079) 128 1 (ReadZero.L 94787 119 171) ltac:(vm_compute;auto) ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity) V0) as V1.
 pose proof (expand _ (ReadZero.L 94787 119 171) 64 2 (ReadZero.L 94788 122 147) ltac:(vm_compute;auto) ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity) V1) as V2.
 pose proof (expand _ (ReadZero.L 94788 122 147) 64 4 (ReadZero.L 94789 124 262) ltac:(vm_compute;auto) ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity) V2) as V3.
 pose proof (expand _ (ReadZero.L 94789 124 262) 64 8 (ReadZero.L 94791 129 788) ltac:(vm_compute;auto) ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity) V3) as V4.
 pose proof (expand _ (ReadZero.L 94791 129 788) 64 16 (ReadZero.L 94792 131 51) ltac:(vm_compute;auto) ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity) V4) as V5.
 pose proof (expand _ (ReadZero.L 94792 131 51) 64 32 (ReadZero.L 94793 133 466) ltac:(vm_compute;auto) ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity) V5) as V6.
 exact V6.
Qed.
End Logic.
End StqFastTypeScGrow.
