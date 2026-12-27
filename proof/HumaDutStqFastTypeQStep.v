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

Module StqFastTypeQStep.
Definition kept st:=word st 117545.
Definition pop st:=word st 279553.
Definition extended:=join 7 3 (RV.lit 4 0) (node 279553).
Definition high:=join 7 6 (RV.lit 1 0) (node 247224).
Definition short:=Tap 117577 7 (Some 0) 122 159.
Definition hpin:=Pin 279482 124 274.
Definition cpin:=Pin 279480 786 103.
Lemma connections :
 Capture.ff 6 (Tap 247224 6 None 856 714) (Tap 279482 6 None 124 274) /\
 Capture.ff 7 (Tap 247222 7 None 856 712) (Tap 279480 7 None 786 103) /\
 drives hpin 6 (VExprCond (node 2) (tap_expr 6 short) (RV.lit 6 0)) /\
 drives cpin 7 (VExprCond (node 2) (node 117584) (RV.lit 7 0)) /\
 drives (Pin 117577 122 159) 7 (VExprBinOp VBinAdd high extended) /\
 drives (Pin 117584 786 77) 7 (VExprBinOp VBinSub (node 117545) extended).
Proof. vm_compute;repeat constructor;discriminate. Qed.
Section Logic.
Variables d st:State.
Hypothesis H:observed d st.
Lemma ext : good d st 7 extended (pop st).
Proof.
 destruct (PhysicalPc.get _ _ H 279553 3 119 187 ltac:(vm_compute;auto)) as [X A].
 unfold pop. split;[lia|].
 pose proof (join_value d st 4 3 (RV.lit 4 0) (node 279553) 0 _ ltac:(lia) ltac:(lia) eq_refl A) as B.
 rewrite Done.joined,Z.mul_0_l,Z.add_0_l in B by lia. exact B.
Qed.
Lemma move : good d st 6 (tap_expr 6 short) ((SqCursor.head st+pop st) mod 64).
Proof.
 destruct connections as (_&_&_&_&D&_).
 destruct (PhysicalPc.get _ _ H 247224 6 856 714 ltac:(vm_compute;auto)) as [X A].
 pose proof (join_value d st 1 6 (RV.lit 1 0) (node 247224) 0 _ ltac:(lia) ltac:(lia) eq_refl A) as B.
 rewrite Done.joined,Z.mul_0_l,Z.add_0_l in B by lia.
 change (ev d st high=value 7 (SqCursor.head st)) in B.
 destruct ext as [Y C].
 assert (W:word st 117577=(SqCursor.head st+pop st) mod 128).
 { apply (Stq.result _ _ H _ _ _ _ D). apply (compute _ _ H _ _ _ _ _ _ D).
   unfold ev,RV.resize,RV.cast in *. cbn [evalExpr]. rewrite B,C.
   change (value 7 (Z.land (((SqCursor.head st mod 128+pop st mod 128) mod 128) mod 128) (Z.ones 7))
      =value 7 ((SqCursor.head st+pop st) mod 128)).
   rewrite Z.land_ones,!Z.mod_mod by lia. now rewrite <- Z.add_mod by lia. }
 pose proof (good_tap _ _ H 6 short ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate)) as Z0.
 change (good d st 6 (tap_expr 6 short) (bitSlice (word st 117577) 0 6)) in Z0.
 rewrite W,bitSlice_alt in Z0 by lia. unfold bitSlice' in Z0.
 rewrite Z.pow_0_r,Z.div_1_r,Z.mod_mod_divide in Z0 by (try lia;exists 2;lia). exact Z0.
Qed.
Lemma balance : good d st 7 (node 117584) ((kept st-pop st) mod 128).
Proof.
 destruct connections as (_&_&_&_&_&D).
 destruct (PhysicalPc.get _ _ H 117545 7 786 49 ltac:(vm_compute;auto)) as [X A].
 destruct ext as [Y C].
 split;[apply Z.mod_pos_bound;lia|]. apply (compute _ _ H _ _ _ _ _ _ D).
 unfold ev,RV.resize,RV.cast,node. cbn [evalExpr]. unfold ev in C. unfold rd in A. rewrite A,C.
 change (value 7 (Z.land (((word st 117545 mod 2^7-pop st mod 2^7) mod 128) mod 128) (Z.ones 7))
     =value 7 ((word st 117545-pop st) mod 128)).
 rewrite Z.land_ones,!Z.mod_mod,(Z.mod_small _ _ X),(Z.mod_small _ _ Y) by lia. reflexivity.
Qed.
End Logic.
Theorem next start env s j :
 DutTrace.legal start env s (S j) ->
 let st:=fst (s j) in let after:=fst (s (S j)) in
 SqCursor.head after=(if flag st PhysicalGuard.running then (SqCursor.head st+pop st) mod 64 else 0) /\
 MemReadyRing.count after=(if flag st PhysicalGuard.running then (kept st-pop st) mod 128 else 0).
Proof.
 intros L st after.
 destruct connections as (F&G&P&Q&_).
 destruct (DutEdge.at_edge _ _ _ _ L) as [e [O U]].
 destruct (DutInput.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H [X Y]]].
 destruct (Y _ _ _ Retire.reset_row) as [z [Z V]]. destruct (bool1 z Z) as [b ->].
 assert (I : rd d st 2 = value 1 (Z.b2z b)) by exact (eq_trans (X _ _ _ Retire.reset_row) V).
 assert (Enabled : flag st PhysicalGuard.running = b).
 { destruct (Retire.reset_path _ _ b H I) as [_ Q0]. fold st in Q0.
   unfold flag,word. rewrite Q0. destruct b;reflexivity. }
 rewrite Enabled. split.
 - refine (eq_trans (Capture.capture _ _ _ O U _ _ _ F) _).
   exact (Stq.result _ _ H _ _ _ _ P (proj2 (LoadLogic.mux _ _ H _ _ _ 6 _ _ _ _ _ 0 P ltac:(lia) I
     (move _ _ H) (conj (A:=0<=0<2^6) ltac:(lia) eq_refl)))).
 - refine (eq_trans (Capture.capture _ _ _ O U _ _ _ G) _).
   exact (Stq.result _ _ H _ _ _ _ Q (proj2 (LoadLogic.mux _ _ H _ _ _ 7 _ _ _ _ _ 0 Q ltac:(lia) I
     (balance _ _ H) (conj (A:=0<=0<2^7) ltac:(lia) eq_refl)))).
Qed.
End StqFastTypeQStep.
