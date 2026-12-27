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
From Huma Require Import HumaDutGprOpSelect.
Module CsrPathMux.
Import GprOpSelect.
Definition mask x:=(parts (parts (parts (Z.b2z (x=?16)) (Z.b2z (x=?17)) 1 1) (parts (Z.b2z (x=?7)) (Z.b2z (x=?8)) 1 1) 2 2) (parts (parts (parts (Z.b2z (x=?9)) (Z.b2z (x=?14)) 1 1) (parts (Z.b2z (x=?15)) (Z.b2z (x=?12)) 1 1) 2 2) (parts (parts (Z.b2z (x=?13)) (Z.b2z (x=?10)) 1 1) (parts (Z.b2z (x=?11)) (Z.b2z (x=?19)) 1 1) 2 2) 4 4) 4 8).
Definition code x:=if x=?16 then 14 else if x=?17 then 15 else if x=?7 then 6 else if x=?8 then 7 else if x=?9 then 8 else if x=?14 then 12 else if x=?15 then 13 else if x=?12 then 10 else if x=?13 then 11 else if x=?10 then 9 else if x=?11 then 16 else if x=?19 then 20 else 1.
Definition cases:=[(0,1);(2048,14);(1024,15);(512,6);(256,7);(128,8);(64,12);(32,13);(16,10);(8,11);(4,9);(2,16);(1,20)].
Lemma patterns x : 0<=x<32 -> In (mask x,code x) cases /\ (code x=6 -> x=7).
Proof.
 assert (T:forallb (fun i=> let y:=Z.of_nat i in
   existsb (fun p=> (mask y=?fst p)&&(code y=?snd p)) cases &&
    (negb (code y=?6)||(y=?7))) (seq 0 32)=true) by (vm_compute;reflexivity).
 intro X. 
 rewrite forallb_forall in T. specialize (T _ (proj2 (in_seq 32 0 (Z.to_nat x)) ltac:(lia))).
 cbv zeta in T. rewrite Z2Nat.id in T by lia.
 rewrite andb_true_iff,existsb_exists,orb_true_iff,negb_true_iff,Z.eqb_neq,Z.eqb_eq in T.
 destruct T as [[[a b] [P E]] U]. cbn [fst snd] in E. rewrite andb_true_iff,!Z.eqb_eq in E.
 split;[now rewrite (proj1 E),(proj2 E)|tauto].
Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma cmp p l c : atwidth (ty p) 5 ->
 eq3 p l c -> 0<=c<32 -> ev d st (op l)=value 1 (Z.b2z (word st (id (ty p))=?c)).
Proof.
 intros W D V. destruct (PhysicalPc.get _ _ H _ _ _ _ W) as [B R].
 apply (compute _ _ H _ _ _ _ _ _ D).
 unfold ev,op,node,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold rd in R. rewrite R.
 set (x:=word st (id (ty p))) in *.
 change (value 1 (Z.land ((Z.b2z ((x mod 32) =? c mod 32) mod 2) mod 2) 1)=value 1 (Z.b2z (x=?c))).
 change (0<=x<32) in B. rewrite (Z.mod_small _ _ V),(Z.mod_small _ _ B).
 destruct (x=?c);reflexivity.
Qed.
Lemma vector p : verified p ->
 ev d st (choice p)=value 12 (mask (word st (id (ty p)))).
Proof.
 intros (W & _ & _ & D0 & D1 & D2 & D3 & D4 & D5 & D6 & D7 & D8 & D9 & D10 & D11).
 exact (join_value d st 4 8 _ _ _ _ ltac:(lia) ltac:(lia)
 (join_value d st 2 2 _ _ _ _ ltac:(lia) ltac:(lia)
 (join_value d st 1 1 _ _ _ _ ltac:(lia) ltac:(lia)
 (cmp _ _ _ W D0 ltac:(lia))
 (cmp _ _ _ W D1 ltac:(lia)))
 (join_value d st 1 1 _ _ _ _ ltac:(lia) ltac:(lia)
 (cmp _ _ _ W D2 ltac:(lia))
 (cmp _ _ _ W D3 ltac:(lia))))
 (join_value d st 4 4 _ _ _ _ ltac:(lia) ltac:(lia)
 (join_value d st 2 2 _ _ _ _ ltac:(lia) ltac:(lia)
 (join_value d st 1 1 _ _ _ _ ltac:(lia) ltac:(lia)
 (cmp _ _ _ W D4 ltac:(lia))
 (cmp _ _ _ W D5 ltac:(lia)))
 (join_value d st 1 1 _ _ _ _ ltac:(lia) ltac:(lia)
 (cmp _ _ _ W D6 ltac:(lia))
 (cmp _ _ _ W D7 ltac:(lia))))
 (join_value d st 2 2 _ _ _ _ ltac:(lia) ltac:(lia)
 (join_value d st 1 1 _ _ _ _ ltac:(lia) ltac:(lia)
 (cmp _ _ _ W D8 ltac:(lia))
 (cmp _ _ _ W D9 ltac:(lia)))
 (join_value d st 1 1 _ _ _ _ ltac:(lia) ltac:(lia)
 (cmp _ _ _ W D10 ltac:(lia))
 (cmp _ _ _ W D11 ltac:(lia)))))).
Qed.
Lemma outputs p u v : routed d st -> verified p ->
 ev d st (choice p)=value 12 u -> In (u,v) cases -> word st (id (result p))=v.
Proof.
 intros I T Q P. destruct T as (_ & A & D & _).
 destruct (I _ _ _ A) as [a V].
 assert (B:0<=v<2^5).
 { unfold cases in P. cbn [In] in P. repeat destruct P as [P|P];try contradiction;inversion P;lia. }
 refine (MatchFtqBus.same d st _ _ _ (conj B _)).
 apply (compute _ _ H _ _ _ _ _ _ D).
 unfold ev,tree,op,node,RV.resize,RV.cast. cbn [evalExpr sfbits].
 unfold ev in Q. unfold rd in V. rewrite Q,V.
 unfold cases in P. cbn [In] in P. repeat destruct P as [P|P];try contradiction;inversion P;reflexivity.
Qed.
Lemma decode p : routed d st -> verified p -> word st (id (result p))=6 -> word st (id (ty p))=7.
Proof.
 intros I T V. destruct (patterns _ (proj1 (PhysicalPc.get _ _ H _ _ _ _ (proj1 T)))) as [C A].
 apply A. exact (eq_trans (eq_sym (outputs _ _ _ I T (vector p T) C)) V).
Qed.
End Circuit.
End CsrPathMux.
