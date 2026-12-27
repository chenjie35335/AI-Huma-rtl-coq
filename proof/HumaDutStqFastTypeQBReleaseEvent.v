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
From Huma Require Import HumaDutStqFastTypeQBPack .
From Huma Require Import HumaDutStqFastTypeQBNow .
From Huma Require Import HumaDutStqFastTypeQBNowEdge HumaDutReclaim HumaDutStqFastTypeQBOrigin.
From Huma Require Import HumaDutStqFastTypeQBFire .
From Huma Require Import HumaDutStqFastTypeQBUnion HumaDutWbRobMask HumaDutStqFastTypeQIdCert.
From Huma Require Import HumaDutStqFastTypeQBGrantTree HumaDutNpcDeepTagRelay HumaDutNpcDeepRelay HumaDutStqFastTypeQBClear HumaDutCapture HumaDutStqFastTypeQCutTag.
From Huma Require Import HumaDutStqFastTypeQBReleasePins HumaDutRobDoneExecute HumaDutRobDoneHead HumaDutRobDoneCursor HumaDutRobDoneCapacity HumaDutCsrIrq HumaDutReadRoute HumaDutRetire HumaDutStqFastTypeQBKeep.
From Huma Require Import HumaDutStqFastTypeQBReleaseSrc HumaDutNpcDeepTagHeld HumaDutNpcDeepTagClaim HumaDutNpcDeepTagMarked HumaDutNpcDeepTagStep HumaDutNpcDeepJointLaunch HumaDutNpcDeepJointAll HumaDutNpcDeepJointAlive HumaDutNpcDeepJointWait HumaDutNpcDeepJointBlock HumaDutNpcDeepJointRedirect HumaDutNpcDeepLifeWindow HumaDutNpcDeepLifeWait HumaDutNpcDeepLifeGiven HumaDutNpcDeepPickAssignment HumaDutStqFastTypeQBBirth HumaDutStqFastTypeQBTagReplay HumaDutRobDoneIssue HumaDutRobDoneIssueData HumaDutRobDoneLaunch HumaDutRobDoneHistory HumaDutRobDonePacket HumaDutArbBus HumaDutStqFastTypeQREdge.
Module StqFastTypeQBReleaseEvent.
Import RobExecute RobIssueData ArbBus RobIssue NpcDeepRelay NpcDeepTagStep NpcDeepTagRelay StqFastTypeQBReleasePins.
Theorem feedback init env s j l k :
 DutTrace.legal init env s (S j) -> flag (fst(s(S j))) (done l)=true -> 0<=k<32 ->
 let st:=fst(s j) in let after:=fst(s(S j)) in
 label after l=serial (word st (channel l)) /\
 Z.testbit (deps after l) k=(contains (word st (channel l)) k && negb (StqFastTypeQBClear.cleared st k)).
Proof.
 intros L C K st after.
 destruct (StqFastTypeQBReleaseSrc.recent _ _ _ _ _ L C) as [R I].
 destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 destruct (DutInput.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [g [G [A D]]].
 pose proof (driven g st _ _ _ _ true G (eq_trans (A _ _ _ Retire.reset_row) (proj2 R))
    (good_packet l) ltac:(destruct l;vm_compute;reflexivity) (eqn_addr l)) as X.
 exact (route _ _ _ _ _ H U X I K).
Qed.
Definition emitted (s:nat->IFF) h t m l:=
 NpcDeepPickAssignment.path s t m h l /\ flag (fst (s h)) (issued l)=true /\
 flag (fst (s (S h))) (done l)=true.
Definition delivery env s x k h t m l:=x=S(S h) /\ emitted s h t m l /\
 StqFastTypeQBTagReplay.dispatched (fst (s (S t))) m=k /\
 DutTrace.signal (env (S h)) reset_n_id 1 1 /\ NpcDeepLifeGiven.branch (fst(s(S t))) m /\
 StqFastTypeQBBirth.branch env s (S h) (Z.to_nat (RobIssueData.source (fst(s h)) l)) (S t) m.
Theorem event start env s x k :
 DutTrace.legal start env s x -> (0<x)%nat -> RobHistory.redirects env s x ->
 NpcDeepJointAlive.windows env s x -> (forall p,(p<x)%nat -> NpcDeepJointLaunch.repair s p) ->
 0<=k<32 -> StqFastTypeQBClear.cleared (fst (s x)) k=true ->
 exists h t m l, delivery env s x k h t m l.
Proof.
 intros L X D W R K B. destruct x as [|x];[lia|].
 destruct (StqFastTypeQBReleaseSrc.witness _ _ _ _ _ L K B) as [F [l [C Y]]].
 pose proof (DutEdge.previous _ _ _ _ L) as J.
 pose proof (StqFastTypeQREdge.positive _ _ _ _ J F) as U. destruct x as [|h];[lia|].
 destruct (StqFastTypeQBReleaseSrc.recent _ _ _ _ _ J C) as [P I].
 assert (A:NpcDeepJointAlive.windows env s h) by (intros a T;apply W;lia).
 assert (Q:NpcDeepJointAll.recovery s h) by (intros a T;apply R;lia).
 pose proof (NpcDeepJointRedirect.active env h P) as Power.
 destruct (NpcDeepTagClaim.issue _ _ _ _ _ J A Q Power I) as [t [m (V&E&Z&O)]].
 exists h,t,m,l. split;[reflexivity|]. split;[exact (conj Z (conj I C))|]. split.
 - rewrite <-Y, (proj1 (feedback _ _ _ _ _ _ J C K)).
   exact (eq_sym (proj1 (NpcDeepTagHeld.read _ _ _ _ _ _ _ _ (DutEdge.previous _ _ _ _ J) K (proj1 V) E Z))).
 - set (n:=Z.to_nat (RobIssueData.source (fst (s h)) l)) in *. split;[exact F|split;[exact E|]].
   destruct Z as [i [[M _] _]].
   apply (NpcDeepTagMarked.source _ _ _ _ (S t) n m J ltac:(intros p T;apply D;lia) ltac:(lia) V O).

   destruct (NpcDeepJointWait.pending _ _ _ _ l J A Q Power I) as (_ & Live & N & _).
   destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ J)) as [d H].
   assert (Run:NpcDeepLifeWindow.running env s h) by exact (conj Power (RobLaunch.launch _ _ l H I)).
   split.
   + unfold n,RobIssueData.source. pose proof (bitSlice_bounds 19 26 (word (fst(s h)) (RobIssueData.channel l))).
     change (0<=bitSlice (word (fst(s h)) (RobIssueData.channel l)) 19 26<128) in H0. lia.
   + refine (NpcDeepLifeWindow.advance _ _ _ _ _ J Run Live (NpcDeepLifeWait.retained _ _ _ _ _ J Run
      (NpcDeepJointRedirect.active env (S h) F) _ N)).
     unfold NpcDeepLifeWait.survives. rewrite (NpcDeepJointBlock.ordinary _ _ l H I). discriminate.
Qed.
End StqFastTypeQBReleaseEvent.
