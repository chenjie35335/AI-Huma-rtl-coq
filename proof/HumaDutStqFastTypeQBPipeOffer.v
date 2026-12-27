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

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutMatchTree HumaDutMatchExtract HumaDutMatchPipe HumaDutMatchRename HumaDutMatchDecode
  HumaDutMatchFtqLogic HumaDutLoadCore HumaDutMatchLatch HumaDutMatchDispatch HumaDutStqWrite.
Import MatchTree MatchExtract MatchPipe LoadLogic.
From Huma Require Import HumaDutMatchDecodeBus HumaDutMatchReplay.
Import MatchDecodeBus MatchReplay.
From Huma Require Import HumaDutMatchPipeEdge HumaDutStq HumaDutExLoadBits HumaDutStqFastTypeQBMatrix HumaDutStqFastTypeQBClear HumaDutStqFastTypeQBDispatch.
From Huma Require Import HumaDutStqFastTypeQBStage .
From Huma Require Import HumaDutStqFastTypeQBTransfer .
From Huma Require Import HumaDutStqFastTypeQBStageBits .
From Huma Require Import HumaDutStqFastTypeQBEdge HumaDutStqFastTypeQBTrace.
From Huma Require Import HumaDutStqFastTypeQBTime .
From Huma Require Import HumaDutStqFastTypeQBPrefix HumaDutReadRoute.
From Huma Require Import HumaDutStqFastTypeQBPack HumaDutStqFastTypeQBValid.
From Huma Require Import HumaDutStqFastTypeQBAlive HumaDutStqFastTypeQBLaneDrop HumaDutStqFastTypeQBFireRoute HumaDutReadRoute HumaDutRobDoneBase.
From Huma Require Import HumaDutStqFastTypeQBPipeDecode HumaDutRobDoneTally HumaDutRobDoneGrant HumaDutRobDoneSend HumaDutCsrIrq HumaDutStqFastTypeQBNoKill HumaDutResetOffers HumaDutResetRename HumaDutStateNextOnce HumaDutRobDoneHead HumaDutNpcNextCache.
Module StqFastTypeQBPipeOffer.
Import ResetOffers ResetRename RobTally StateNextOnce StqFastTypeQBFireRoute.
Lemma advance start env s j i : DutTrace.legal start env s (S j) -> (i<8)%nat ->
 let st:=fst (s j) in powered (env j)=true -> flag st 89879=false -> flag st 236994=false ->
 offer (fst (s (S j))) i = if take_rename st then permit st i else offer st i && negb (flag st (nth i send 0)).
Proof.
 intros L I st P F M. destruct (DutEdge.at_edge _ _ _ _ L) as [g [A U]].
 rewrite (StateNextOnce.capture _ _ _ A U _ I).
 destruct (MatchDecodeBus.reset _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H R]]. rewrite P in R.
 fold st in H,R |- *.
 destruct (StateNextOnce.links _ I) as [InL [Bit Code]].
 pose proof (proj1 (forallb_forall _ _) ResetOffers.checked _ (nth_error_In _ _ InL)) as X.
 unfold verify in X. do 8 rewrite andb_true_iff in X.
 destruct X as [[[[[[[[L0 M0] B] B1] U0] V] T] S] Z].
 pose proof (NpcNextCache.cache_ok ResetOffers.mask cells) as C.
 pose proof (StqFastTypeQBFireRoute.left H _ I) as Q.
 pose proof (wire_ok _ C _ _ V) as VR. rewrite Bit in VR.
 assert (D:PhysicalGuard.read d st (nth i send 0) (flag st (nth i send 0))).
 { do 8 (destruct i;[shelve|]);lia. Unshelve.
   - exact (tap_bit _ _ H 223706 436 949 ltac:(vm_compute;auto)).
   - exact (tap_bit _ _ H 223729 453 8 ltac:(vm_compute;auto)).
   - exact (tap_bit _ _ H 223748 455 297 ltac:(vm_compute;auto)).
   - exact (tap_bit _ _ H 223767 455 298 ltac:(vm_compute;auto)).
   - exact (tap_bit _ _ H 223786 455 299 ltac:(vm_compute;auto)).
   - exact (tap_bit _ _ H 223807 455 300 ltac:(vm_compute;auto)).
   - exact (tap_bit _ _ H 223826 455 301 ltac:(vm_compute;auto)).
   - exact (tap_bit _ _ H 223847 455 302 ltac:(vm_compute;auto)).

 }
 pose proof (RobGrant.logical_not _ _ H _ _ _ _ _ Code D) as N.
 assert (Y:PhysicalGuard.read d st (id (right_out (atlane i))) (offer st i && negb (flag st (nth i send 0)))).
 { apply (compute _ _ H _ _ _ _ _ _ VR).
   pose proof (RobTally.offered _ _ H i I) as J. change (ev d st (sel 235779 (Z.of_nat i))=value 1 (Z.b2z (offer st i))) in J.
   unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in J. rewrite J.
   unfold op,node. cbn [evalExpr]. unfold PhysicalGuard.read in N. rewrite N.
   destruct (offer st i),(flag st (nth i send 0));reflexivity. }
 pose proof (tap_bit _ _ H 223849 453 15 ltac:(vm_compute;auto)) as D1.
 assert (G:PhysicalGuard.read d st (mux (atlane i))
    (if take_rename st then permit st i else offer st i && negb (flag st (nth i send 0)))).
 { apply (compute _ _ H _ _ _ _ _ _ (wire_ok _ C _ _ T)).
   unfold ev,RV.resize,RV.cast,op,node. cbn [evalExpr].
   unfold PhysicalGuard.read in Y,D1,Q. unfold rd in Q. rewrite Y,D1,Q.
   unfold take_rename. destruct (flag st 223849), (permit st i), (offer st i), (flag st (nth i send 0));reflexivity. }
 pose proof (StqFastTypeQBNoKill.enabled _ _ H) as E. rewrite F,M in E.
 pose proof (CsrIrq.land d st H _ _ _ _ _ _ _ (wire_ok _ C _ _ S) E G) as Gate.
 apply (ReadRoute.bit_value d st). exact (RobHead.g d st H _ _ _ _ _ _ _ (Z.b2z (if take_rename st then permit st i else offer st i && negb (flag st (nth i send 0))))
   (wire_ok _ C _ _ Z) ltac:(lia) R ltac:(lia) ltac:(destruct (if take_rename st then _ else _);cbn;lia) Gate).
Qed.
End StqFastTypeQBPipeOffer.
