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
From Huma Require Import HumaDutGprPermitTree.
From Huma Require Import HumaDutMatchPipeEdge HumaDutMatchReplay HumaDutGprPermitEval
 HumaDutMatchPath HumaDutMatchMux HumaDutGprCommit HumaDutWb.
From Huma Require Import HumaDutGprPermitFlow HumaDutGprPermitPins HumaDutGprPermit
 HumaDutMatchRoutes HumaDutGprOriginLink HumaDutReclaim HumaDutArbKill HumaDutCsrIrq.
Import GprPermitTree GprPermitFast GprPermitEval.
From Huma Require Import HumaDutGprPositiveMask.
From Huma Require Import HumaDutGprPositivePins.
From Huma Require Import HumaDutGprPositiveBit.
From Huma Require Import HumaDutGprPositiveOp.
From Huma Require Import HumaDutGprPositiveFields.
From Huma Require Import HumaDutGprPositiveFlow HumaDutStqFastTypeFault.
From Huma Require Import HumaDutGprPositiveReplay HumaDutGprAddr HumaDutRdPlan HumaDutRdLookup
 HumaDutRdDecode HumaDutNoWrite HumaDutUpper HumaDutResultRd HumaDutLoadDecode HumaDutUValue.
From Huma Require Import HumaDutGprPositiveLookup HumaDutGprOriginCommit HumaDutFetchLine
 HumaDutExLoadReplay HumaDutChecker HumaDutCapture0.
From Huma Require Import HumaDutGprPositiveAddress HumaDutStqFastTypePf HumaDutCsrEvent HumaDutGprSplit
 HumaDutGprData HumaDutGprTrace HumaDutRobMask.
From Huma Require Import HumaDutGprPositive HumaDutStqFastTypeRetire HumaDutLdEnable
 HumaDutLdStep HumaDutRdStep HumaDutExDivRoute HumaDutWbRobExplain HumaDutWbRobExecution
 HumaDutWbRobTransition HumaDutWbRobLoadFire HumaDutWbRobFall HumaDutWbRobNonzero
 HumaDutWbRobExclusive HumaDutWbRobPacket HumaDutWbRobCommit HumaDutWbRob
 HumaDutArbIssue HumaDutArbExec HumaDutArbInteger HumaDutArbProducer HumaDutArbKill.
From Huma Require Import HumaDutGprOpFlow HumaDutGprOpRaw HumaDutGprOpPins HumaDutGprLastImmRaw HumaDutGprLastImmPins
 HumaDutGprLastNormal HumaDutStqFastTypeTree HumaDutStqFastTypePins HumaDutStqFastTypeEval HumaDutStqFastTypeGate HumaDutExAlu.

From Huma Require Import HumaDutLoadHistory HumaDutStqFastTypeFlow HumaDutPc HumaDutCsrPathId HumaDutCsrPathFlow HumaDutCsrPathRaw HumaDutCsrPathField HumaDutCsrNormalImmediate HumaDutNpcDeepFormats HumaDutNpcDeepDecode HumaDutNpcDeepPins.

From Huma Require Import HumaDutGprIqHistory HumaDutCsrPathDecoded HumaDutRobDoneDispatch HumaDutGprOpIqTree
 HumaDutGprOpIqPacket HumaDutGprOpIqRoute HumaDutCsrPathIqFf HumaDutCsrPathIq.
From Huma Require Import HumaDutCsrPathDispatch HumaDutCsrPathLink HumaDutCsrNormalSlotFields HumaDutCsrNormalIssue.

From Huma Require Import HumaDutMatchRead HumaDutCsrPathRename HumaDutGprLastOp HumaDutSqNextReplay HumaDutStqFastTypeLink
 HumaDutGprIqGrant HumaDutCsrPathRequest HumaDutCsrPathWindow HumaDutCsrNormalSlotMux HumaDutCsrNormalSlotHistory HumaDutCsrPathCommit.
From Huma Require Import HumaDutCsrPathAllocation HumaDutCsrPathClassFlow.
From Huma Require Import HumaDutCsrPathElim HumaDutWbRobGroup HumaDutGprIqDispatch HumaDutGprIqLayout.
From Huma Require Import HumaDutCsrPathRowIssue HumaDutCsrPathRowLaunch HumaDutCsrPathClassHistory HumaDutCsrNormalSlotGate.
From Huma Require Import HumaDutCsrPathMux HumaDutGprOpSelect HumaDutGprOpSource HumaDutExAluGpr HumaDutCsrPathRowHistory.
From Huma Require Import HumaDutNpcDeepLifeWindow HumaDutNpcDeepLifeWait
 HumaDutRobDoneRecovery HumaDutRobDoneProgress HumaDutRobDoneStep HumaDutRobDoneOccupancy HumaDutRobDoneSpan
 HumaDutRobDoneCapacity HumaDutRobDoneRetention HumaDutSqNextFields HumaDutSqNextEntries HumaDutCsrPathHead HumaDutWbRobOrigin.
From Huma Require Import HumaDutCsrPathResident HumaDutCsrPathSerialFirst HumaDutCsrPathSerialType
 HumaDutCsrPathRowCsr HumaDutCsrPathClassHistory.
From Huma Require Import HumaDutCsrPathSerialOwner HumaDutCsrNormalBuffer HumaDutCsrNormalHistory.
From Huma Require Import HumaDutTrapPriority HumaDutBankRead HumaDutCsrPathSerialLive.
From Huma Require Import HumaDutWbRobExpected HumaDutWbRobCapture HumaDutCsrPathProgress.
From Huma Require Import HumaDutCsrPathCompletion HumaDutCsrPathGroup HumaDutCsrPathGroupFlow
 HumaDutCsrPathGroupElim.
From Huma Require Import HumaDutCsrPathGroupDone HumaDutCsrPathHeld HumaDutCsrPathReadValue HumaDutCsrPathResult HumaDutBankRef HumaDutBankPins HumaDutCsrPathPacket HumaDutCsrNormalReadResult HumaDutCsrPathRoute HumaDutCsrNormalOrigin HumaDutCsrNormalRequest HumaDutStatusBits HumaDutExMulResult HumaDutGprPacket HumaDutCsrNormalData HumaDutResultPath.
From Huma Require Import HumaDutCsrPathReadFamily.
From Huma Require Import HumaDutCsrPathDstSlot HumaDutCsrPathDstIssue HumaDutCsrPathAllow.
Module CsrPathGprRoute.
Import CsrPathReadFamily CsrPathRequest WbRobRetained CsrPathLink.
Lemma mapped d st w l r : observed d st -> In (w,(l,r)) WbRob.mapping ->
 ReadZero.id (WbRob.completion w)=57471 ->
 ReadZero.id (WbRob.packet w)=53201 /\ ArbInteger.result st r=word st 53437.
Proof.
 intros H M T.
 assert (T0: forallb (fun p =>
    negb (ReadZero.id (WbRob.completion (fst p))=?57471) ||
    ((ReadZero.id (WbRob.packet (fst p))=?53201) &&
     (ReadZero.id (ArbExec.result (snd (snd p)))=?53437))) WbRob.mapping=true)
   by (vm_compute;reflexivity).
 pose proof (proj1 (forallb_forall _ _) T0 _ M) as I. cbn [fst snd] in I.
 rewrite T,Z.eqb_refl in I. cbn [negb orb] in I.
 rewrite andb_true_iff,!Z.eqb_eq in I. destruct I as [P Q].
 split.
 - exact P.
 - destruct (WbRob.wiring _ _ _ M) as (_&_&_&_&_&_&_&_&_&_&K&_).
   rewrite <-Q, (ArbExec.path _ _ _ _ H K). symmetry. exact (ArbInteger.selected _ _ H _).
Qed.

Lemma read_index d ex : observed d ex -> flag ex 52768=true -> word ex 53425=word ex 236238.
Proof.
  intros H T.
  assert (Z0:good d ex 12 (RV.lit 12 0) 0) by (split;[lia|reflexivity]).
  pose proof (tap_bit _ _ H 52768 296 94 ltac:(vm_compute;auto)) as V. rewrite T in V.
  destruct (mux d ex H 53425 296 938 12 52768 (node 236238) (RV.lit 12 0) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) V (PhysicalPc.get _ _ H 236238 12 849 266 ltac:(vm_compute;auto)) Z0) as [_ P].
  change (rd d ex 53425 = value 12 (word ex 236238)) in P.
  rewrite (proj1 (typed _ _ H 296 938 53425 12 ltac:(vm_compute;auto))) in P.
  unfold word. now rewrite P.
Qed.
Lemma read init env s k i t m h f :
 DutTrace.legal init env s (S k) -> let old:=fst(s k) in let x:=instruction s k old i in
 Priority.event (env k) (env (S k)) old i -> LdEnable.trap old=false ->
 candidate x=true -> bitSlice x 20 32=CsrPathReadFamily.address f ->
 WbRobGeneration.origin env s k (RobPhysical.index old i) t m -> (S(S t)<=h<k)%nat ->
 stable env s h k f -> flag (fst(s h)) 52768=true ->
 StqWrite.cut (GprOrigin.source s k i) 108 1=1 ->
 let st:=fst(s h) in
 flag st PhysicalGuard.running=true /\ flag st 89879=false /\
 flag st 236676=true /\ word st 236677=WbRobOwned.rename s t m /\ word st 57202=value_at old f.
Proof.
 intros L old x E N X Addr O J Stable Flag Mark st.
 pose proof O as [[_ [C _]] _].
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 assert (D:forall q,(h<=q<k)%nat -> MatchDecodeBus.powered (env q)=true /\ flag (fst(s q)) 89879=false).
 { intros q B. split;[|exact (proj1 (proj2 (C q ltac:(lia))))].
   pose proof (proj2 (proj1 (C q ltac:(lia)))) as R.
   change (sfind 2 (env q)=value 1 1) in R. unfold MatchDecodeBus.powered,flag,word. rewrite R. reflexivity. }
 assert (V:CsrPathWindow.live s h k).
 { split;[lia|]. split;[exact Flag|]. intros q B.
   destruct (MatchDecodeBus.reset _ _ _ _ (prefix _ _ _ _ q P ltac:(lia))) as [d [H Y]].
   destruct (D q B) as [R Z]. unfold CsrPathWindow.keep. rewrite (CsrPathProgress.quiet _ _ H Z).
   unfold flag,word. rewrite (proj2 (Retire.reset_path _ _ _ H Y)),R. reflexivity. }
 assert (R:unflushed s h k) by (intros q B;exact (proj2 (D q ltac:(lia)))).
 destruct (CsrPathSerialLive.trace _ _ _ _ _ _ L E V R) as (K&u&p&G&row&[Z [_ Take]]&Put).
 pose proof (proj1 (CsrPathCompletion.seed _ _ _ _ _ _ _ P O)) as A.
 destruct (WbRobNonzero.unique _ _ _ _ _ _ _ _ _ P A G) as [<- <-].
 assert (Route:GprIqGrant.route s t m (CsrNormalSlotHistory.last_load s h) 16304).
 { apply (GprIqDispatch.select _ _ _ _ _ _ _ P A
       (proj2 (CsrPathClassHistory.decoded _ _ _ _ _ L E K) _ _ A)).
   exists row,0%nat. split;[exact Z|]. split;[lia|]. split;[reflexivity|exact (conj Put Take)]. }
 assert (F:fields (src s h) x).
 { refine (proj2 (CsrPathAllocation.single _ _ _ _ _ _ L E N K (conj V (or_intror R)) X _)).
   intros t0 m0 A0. destruct (WbRobNonzero.unique _ _ _ _ _ _ _ _ _ P A A0) as [<- <-]. exact Route. }
 pose proof (prefix _ _ _ _ h P ltac:(lia)) as PH.
 destruct (Frame.at_edge _ _ _ _ PH) as [d H].
 destruct (RobPhysical.event _ _ _ _ _ L E) as (I & Cursor & _).
 set (n:=RobPhysical.index old i) in *.
 assert (B:(n<128)%nat) by exact (proj1 (RobPort.coordinates _ _ Cursor I)).
 assert (NZ:GprOrigin.replay s k n<>0).
 { change (GprOrigin.source s k i<>0). intro Q. rewrite Q in Mark. discriminate. }
 pose proof (GprLastOp.allocated _ _ _ _ n t m P B A NZ) as Alloc.
 change (GprOrigin.source s k i=WbRobOrdinary.packet s t m) in Alloc. rewrite Alloc in Mark.
 destruct (CsrPathAllocation.lifetime _ _ _ _ n P B NZ) as (u&p&A0&Run).
 destruct (WbRobNonzero.unique _ _ _ _ _ _ _ _ _ P A A0) as [<- <-].
 pose proof (CsrNormalSlotGate.live _ _ H Flag) as Live.
 pose proof (proj1 (CsrNormalSlotHistory.past _ _ _ _ PH ltac:(lia) Live)) as LL.
 pose proof (prefix _ _ _ _ _ PH (Nat.lt_le_incl _ _ LL)) as PL.
 pose proof (GprIqHistory.arrived _ _ _ t m _ 16304 PL (fun q Q=>Run q ltac:(lia))
    (GprIqGrant.select _ _ _ _ _ _ _ PL Route)) as Arr.
 destruct (CsrPathDstIssue.read _ _ _ _ _ _ (prefix _ _ _ _ (S t) P ltac:(lia)) 
      (proj1 (proj1 (proj2 A))) Mark Arr) as [En Tag].
 destruct (CsrPathDstSlot.past _ _ _ _ PH ltac:(lia) Live) as [D0 D1].
 refine (conj (Run h ltac:(lia)) (conj (proj2 (D h ltac:(lia))) (conj _ (conj (eq_trans D1 Tag) _)))).
 { unfold flag,st. rewrite D0,En. reflexivity. }
 unfold old,st. rewrite <- (CsrPathReadFamily.hold _ _ _ h k f P ltac:(lia) D Stable).
 apply (CsrPathReadFamily.physical_value _ _ _ H).
 destruct (CsrNormalSlotHistory.past _ _ _ _ (prefix _ _ _ _ h P ltac:(lia)) ltac:(lia)
   (CsrNormalSlotGate.live _ _ H Flag)) as (_&_&_&_&_&_&_&_&Idx).
 exact (eq_trans (read_index _ _ H Flag) (eq_trans Idx (eq_trans (proj2 (proj2 (proj2 F))) Addr))).
Qed.
End CsrPathGprRoute.
