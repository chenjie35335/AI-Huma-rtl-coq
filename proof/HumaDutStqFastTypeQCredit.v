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
 HumaDutReclaim HumaDutCsrIrq HumaDutSqNextPins HumaDutLoadAddress HumaDutArbBus HumaDutStqTrace
 HumaDutReadRoute.
From Huma Require Import HumaDutSqCursor HumaDutStqUpdate HumaDutSqNextCert HumaDutStqDataForward HumaDutArbMarks HumaDutStqDataPath HumaDutRobDoneTally.
Import Stq StqWrite.
From Huma Require Import HumaDutNpcNextGates HumaDutNpcNextExpect HumaDutNpcNextCarry
 HumaDutNpcNextTable HumaDutNpcNextPort HumaDutWbRobCommit HumaDutSqNextWb HumaDutSqNextFields
 HumaDutSqNextEntries HumaDutRobDoneProgress.
From Huma Require Import HumaDutStqCommit HumaDutNpc HumaDutLdEnable HumaDutSqNextGeneration.

From Huma Require Import HumaDutLdOwnerClass HumaDutRobDoneOffers.

From Huma Require Import HumaDutMemReadyStore HumaDutMemReadyRing.

From Huma Require Import HumaDutStqFastTypeQStep.
From Huma Require Import HumaDutStqFastTypeQClamp.

From Huma Require Import HumaDutStqFastTypeQPop HumaStore.
Module StqFastTypeQCredit.
Import StqFastTypeQStep.
Definition accept_i st i:=cm st (StqTrace.lane i).
Definition gain st:=RobTally.tally (accept_i st) 8%nat.
Definition credit st:=Z.min 64 (SqCursor.committed st + gain st).
Definition sums i:=nth i [(Pin 114725 309 226);(Pin 114726 334 164);(Pin 114727 346 107);(Pin 114728 355 292);(Pin 114729 358 148);(Pin 114730 360 472);(Pin 114731 380 159);(Pin 114732 384 231)] (Pin 0 0 0).
Definition expr i:=match i with O=>RV.lit 7 0 | S j=>ref (sums j) end.
Definition extra i:=join 7 1 (RV.lit 6 0) (ref (accept (StqTrace.lane i))).
Lemma checks i : (i<8)%nat ->
 drives (sums i) 7 (VExprBinOp VBinAdd (expr i) (extra i)) /\ at_pin (accept (StqTrace.lane i)) 1.
Proof. intro I. do 8 (destruct i;[vm_compute;repeat constructor;discriminate|]);lia. Qed.
Section Logic.
Variables d st:State.
Hypothesis H:observed d st.
Lemma sum i : (i<=8)%nat -> good d st 7 (expr i) (RobTally.tally (accept_i st) i).
Proof.
 induction i as [|i IH];intro I;[split;[cbn;lia|reflexivity]|]. destruct (IH ltac:(lia)) as [X A].
 destruct (checks i ltac:(lia)) as [T W]. pose proof (flagbit _ _ H _ W) as C.
 assert (B : ev d st (extra i) = value 7 (Z.b2z (accept_i st i))).
 { pose proof (join_value d st 6 1 (RV.lit 6 0) (ref (accept (StqTrace.lane i))) 0 (Z.b2z (accept_i st i))
     ltac:(lia) ltac:(lia) eq_refl C) as Y. destruct (accept_i st i);exact Y. }
 pose proof (RobTally.range (accept_i st) i) as Z0.
 assert (Y:0<=Z.b2z (accept_i st i)<=1) by (destruct (accept_i st i);cbn;lia).
 exact (StqFastTypeQClamp.plus _ _ H _ _ _ _ _ T A B ltac:(lia) ltac:(lia) ltac:(lia)).
Qed.
Hypothesis U:SqCursor.committed st<=64.
Lemma accumulated : good d st 7 (node 114735) (SqCursor.committed st+gain st).
Proof.
 destruct (PhysicalPc.get _ _ H 247221 7 856 711 ltac:(vm_compute;auto)) as [X A].
 fold (SqCursor.committed st) in X,A.
 pose proof (RobTally.range (accept_i st) 8%nat) as Y. fold (gain st) in Y.
 exact (StqFastTypeQClamp.plus _ _ H (Pin 114735 386 213) (node 247221) (node 114732)
   (SqCursor.committed st) (gain st) ltac:(vm_compute;reflexivity) A (proj2 (sum 8%nat ltac:(lia)))
   ltac:(lia) ltac:(lia) ltac:(lia)).
Qed.
Lemma cap : good d st 7 (node 114736) (credit st).
Proof.
 set (x:=SqCursor.committed st + gain st). assert (C:PhysicalGuard.read d st 114734 (x >? 64)).
 { apply (compute _ _ H 114734 1 388 256 (VExprBinOp VBinGt (node 114735) (RV.lit 7 64)) _ ltac:(vm_compute;reflexivity)).
   destruct accumulated as [V A]. fold x in V,A.
   unfold ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in A. rewrite A.
   change (value 1 (Z.land ((Z.b2z (Z.gtb (x mod 2^7) 64) mod 2) mod 2) 1) =value 1 (Z.b2z (x >? 64))).
   rewrite (Z.mod_small _ _ V). destruct (x >? 64);reflexivity. }
 pose proof (LoadLogic.mux _ _ H 114736 391 377 7 114734 (RV.lit 7 64) (node 114735) _ 64 _
   ltac:(vm_compute;reflexivity) ltac:(lia) C ltac:(split;[lia|reflexivity]) accumulated) as M.
 fold x in M. unfold credit. fold x. destruct (x >? 64) eqn:D.
 - apply Z.gtb_lt in D. rewrite Z.min_l by lia. exact M.
 - rewrite Z.min_r by (destruct (Z_lt_ge_dec 64 x);[apply Z.gtb_lt in l;congruence|lia]). exact M.
Qed.
Lemma balance : good d st 7 (node 117586) (credit st-pop st).
Proof.
 destruct cap as [X A]. destruct (ext _ _ H) as [Y C]. pose proof (StqFastTypeQPop.limit _ _ H).
 pose proof (RobTally.range (accept_i st) 8%nat) as R. fold (gain st) in R.
 assert (Z0:pop st<=credit st) by (unfold credit;lia).
 split;[lia|]. apply (compute _ _ H 117586 7 392 809 (VExprBinOp VBinSub (node 114736) extended)
   _ ltac:(vm_compute;reflexivity)).
 unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in A,C. rewrite A,C.
 change (value 7 (Z.land (((credit st mod 2^7-pop st mod 2^7) mod 2^7) mod 2^7) (Z.ones 7))
     =value 7 (credit st-pop st)).
 rewrite Z.land_ones,!Z.mod_mod,(Z.mod_small _ _ X),(Z.mod_small _ _ Y),Z.mod_small by lia. reflexivity.
Qed.
End Logic.
Theorem next start env s j :
 DutTrace.legal start env s (S j) -> SqCursor.committed (fst (s j))<=64 ->
 let st:=fst (s j) in let after:=fst (s (S j)) in
 SqCursor.committed after=(if flag st PhysicalGuard.running then credit st-pop st else 0).
Proof.
 intros L B st after.
 assert (F:Capture.ff 7 (Tap 247221 7 None 856 711) (Tap 279479 7 None 395 568)) by
   (vm_compute;repeat constructor;discriminate).
 assert (P:drives (Pin 279479 395 568) 7 (VExprCond (node 2) (node 117586) (RV.lit 7 0))) by
  (vm_compute;reflexivity).

 destruct (DutEdge.at_edge _ _ _ _ L) as [e [O U]].
 destruct (DutInput.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H [X Y]]].
 destruct (Y _ _ _ Retire.reset_row) as [z [Z V]]. destruct (bool1 z Z) as [b ->].
 assert (I : rd d st 2 = value 1 (Z.b2z b)) by exact (eq_trans (X _ _ _ Retire.reset_row) V).
 assert (Enabled : flag st PhysicalGuard.running = b).
 { destruct (Retire.reset_path _ _ b H I) as [_ Q0]. fold st in Q0.
   unfold flag,word. rewrite Q0. destruct b;reflexivity. }
 rewrite Enabled.
 refine (eq_trans (Capture.capture _ _ _ O U _ _ _ F) _).
 exact (Stq.result _ _ H _ _ _ _ P (proj2 (LoadLogic.mux _ _ H _ _ _ 7 _ _ _ _ _ 0 P ltac:(lia) I
    (balance _ _ H B) (conj (A:=0<=0<2^7) ltac:(lia) eq_refl)))).
Qed.
End StqFastTypeQCredit.
