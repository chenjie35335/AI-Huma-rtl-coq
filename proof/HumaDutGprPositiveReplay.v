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
From Huma Require Import HumaDutPipelineDut.
Import PipelineDut.
From Huma Require Import HumaDutPipelineRob.
From Huma Require Import HumaDutPipelineTransport.
Module GprPositiveReplay.
Import GprPositiveFlow GprPositiveOp MatchPipe MatchDecodeBus MatchExtract GprOrigin GprOriginCert.
Module Fault := StqFastTypeFault.
Module En := GprPermitFlow.
Definition safe x f a b p :=
  writer (x mod 128) -> f=0 ->
  a=bitSlice x 7 12 /\ b=0 /\ p=Z.b2z (negb (bitSlice x 7 12=?0)).
Definition obey z := safe (GprOriginMatch.insn z) (cut z 8 1) (get z Address) (get z Suppress) (get z Permit).
Lemma raw_ok d st i : observed d st -> (i<8)%nat ->
  safe (fst (fst (queued st i))) (slice st (Loc (queue_key i) 10) 1)
   (slice st (single (raw Rd i)) 6) (slice st (single (raw Fp i)) 1)
   (slice st (single (En.raw i)) 1).
Proof.
  intros H I W F. destruct (GprPermit.ids _ I) as [Q P].
  set (q:=queue (GprPermitPins.port i)). fold q in Q.
  change (writer (cut (word st (queue_key i)) 11 32 mod 2^7)) in W.
  rewrite <- Q,<- (StqWrite.cut_zero _ 7 ltac:(lia)) in W.
  change (writer (cut (bitSlice (word st (id q)) 11 (11+32)) 0 7)) in W.
  rewrite (nested _ 11 32 0 7 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) in W.
  change (cut (word st (queue_key i)) 10 1=0) in F. rewrite <- Q in F.
  destruct (GprPositivePins.wires _ I) as [R A].
  destruct (GprPositiveFields.decode d st H _ _ (GprPermitPins.each _ I) (GprPositivePins.mux _ I) R A W F)
    as [X [Y Z]].
  set (x:=bitSlice (word st (id q)) 11 (11+32)).
  set (u:=GprPositivePins.port i).
  change (cut (word st (id (GprPositivePins.addr u))) 0 6=bitSlice (bitSlice (word st (queue_key i)) 11 (11+32)) 7 12 /\
    cut (word st (id (GprPositivePins.suppress u))) 0 1=0 /\
    cut (word st (En.raw i)) 0 1=Z.b2z (negb (bitSlice (bitSlice (word st (queue_key i)) 11 (11+32)) 7 12=?0))).
  rewrite <- Q,<- P. fold u in X,Y. rewrite X,Y,Z.
  fold q. fold x.
  assert (J:bitSlice x 7 12=GprPositiveFields.rd5 st q)
    by exact (nested (word st (id q)) 11 32 7 5 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
  rewrite <- J. unfold cut. rewrite !StqWrite.cut_zero by lia.
  pose proof (bitSlice_bounds 7 12 x) as T. change (0<=bitSlice x 7 12<32) in T.
  rewrite (Z.mod_small (bitSlice x 7 12) (2^6) ltac:(lia)).
  destruct (bitSlice x 7 12=?0);repeat split;reflexivity.
Qed.
Lemma zero : safe 0 0 0 0 0.
Proof. intro W. unfold writer,GprPositivePins.codes in W. change (0 mod 128) with 0 in W. cbn [In] in W. intuition lia. Qed.
Lemma decoded_ok start env s j i : DutTrace.legal start env s (S j) -> (i<8)%nat ->
  let st:=fst (s (S j)) in safe (fst (fst (decoded st i))) (Fault.db st i) (db Rd st i) (db Fp st i) (En.db st i).
Proof.
 refine (PipelineTransport.decode (0,0,0,0)
   (fun st l=>(slice st (Loc (queue_key l) 10) 1,slice st (single (raw Rd l)) 6,
     slice st (single (raw Fp l)) 1,slice st (single (En.raw l)) 1))
   (fun st l=>(Fault.db st l,db Rd st l,db Fp st l,En.db st l))
   (fun x p=>safe x (fst (fst (fst p))) (snd (fst (fst p))) (snd (fst p)) (snd p))
   zero raw_ok _ start env s j i).
 - intros a e t k l L I. cbv zeta.
   rewrite (Fault.latchD _ _ _ _ _ L I),(latchD _ _ _ _ _ Rd L I),
    (latchD _ _ _ _ _ Fp L I),(En.latchD _ _ _ _ _ L I).
   destruct (powered (e k)),(take_decode (fst(t k)));reflexivity.
Qed.
Lemma sent start env s j i : DutTrace.legal start env s j -> (i<8)%nat ->
  obey (word (fst (s j)) (in_key i)).
Proof.
 refine (PipelineTransport.send (0,0,0,0)
   (fun st l=>(slice st (Loc (queue_key l) 10) 1,slice st (single (raw Rd l)) 6,
     slice st (single (raw Fp l)) 1,slice st (single (En.raw l)) 1))
   (fun st l=>(Fault.db st l,db Rd st l,db Fp st l,En.db st l))
   (fun st l=>(Fault.rb st l,rb Rd st l,rb Fp st l,En.rb st l))
   (fun st l=>(Fault.wb st l,wb Rd st l,wb Fp st l,En.wb st l))
   (fun x p=>safe x (fst (fst (fst p))) (snd (fst (fst p))) (snd (fst p)) (snd p))
   zero raw_ok _ _ _ start env s j i).
 - intros a e t k l L I. cbv zeta.
   rewrite (Fault.latchD _ _ _ _ _ L I),(latchD _ _ _ _ _ Rd L I),
    (latchD _ _ _ _ _ Fp L I),(En.latchD _ _ _ _ _ L I).
   destruct (powered (e k)),(take_decode (fst(t k)));reflexivity.
 - intros a e t k l L I. cbv zeta.
   rewrite (Fault.latchR _ _ _ _ _ L I),(latchR _ _ _ _ _ Rd L I),
    (latchR _ _ _ _ _ Fp L I),(En.latchR _ _ _ _ _ L I).
   reflexivity.
 - intros a e t k l L I. cbv zeta.
   rewrite (Fault.dispatch _ _ _ _ _ L I),(dispatch _ _ _ _ _ Rd L I),
    (dispatch _ _ _ _ _ Fp L I),(En.dispatch _ _ _ _ _ L I).
   destruct (powered (e k)),(take_rename (fst(t k)));reflexivity.
Qed.
Lemma row start env s j n : DutTrace.legal start env s j -> obey (replay s j n).
Proof.
  assert (Z:obey 0) by exact zero.
  exact (PipelineRob.row start env s j n obey Z (sent start env s)).
Qed.
End GprPositiveReplay.
