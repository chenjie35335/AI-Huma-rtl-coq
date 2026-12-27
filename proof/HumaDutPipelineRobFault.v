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
From Huma Require Import HumaDutMatchReplay HumaDutMatchPipeEdge HumaDutMatchDecodeBus HumaDutMatchPath
  HumaDutMatchHistory HumaDutMatchWrite HumaDutMatchRoutes HumaDutMatchMux HumaDutMatchRead
  HumaDutMatchSource HumaDutChecker HumaDutPriority HumaDutLoadDecode HumaDutMatchFtqRead.
Import MatchReplay MatchPipeEdge MatchDecodeBus.
From Huma Require Import HumaDutStqFastTypeFault HumaDutStqFastTypeQBDOrigin HumaDutStqFastTypePf
 HumaDutGprOriginMatch HumaDutGprOriginLink HumaDutGprOriginCommit HumaDutGprOrigin
 HumaDutWbRobOrigin HumaDutWbRobEdge HumaDutMatchRobPath HumaDutMatchDiagVa HumaDutMatchDiagJoint
 HumaDutRobDoneProgress HumaDutRobDonePhysical HumaDutRobDonePort HumaDutRobDoneCursor
 HumaDutRobDoneCapacity HumaDutRobDoneHistory HumaDutFrontRetired HumaDutSharedIssue HumaDutStqFastTypeQNoA.
Module PipelineRobFault.
Import StqFastTypeFault.
Definition queued_fault (s:nat->IFF) a m := StqWrite.cut (word (fst(s a)) (queue_key m)) 10 1.
Lemma rename init env s h a m :
 DutTrace.legal init env s (S h) -> (m<8)%nat -> rename_time env s (S h)=Some a ->
 wb (fst(s h)) m=queued_fault s a m.
Proof.
 induction h as [|h IH];intros L I;pose proof (DutEdge.previous _ _ _ _ L) as P;
 rewrite (dispatch _ _ _ _ _ P I);cbn [rename_time];unfold at_cycle;
 destruct (powered _);try discriminate;destruct (take_rename _);try discriminate;intro R.
 - exact (StqFastTypeQBDOrigin.fault _ _ _ _ _ _ P I R).
 - rewrite (latchR _ _ _ _ _ P I). exact (IH P I R).
Qed.
Lemma packet init env s j n r a m :
 DutTrace.legal init env s j -> nth_error MatchHistory.rows n=Some r ->
 MatchRobPath.rob env s j n r=Some(a,m) ->
 StqFastTypePf.blocked (GprOrigin.replay s j n)=queued_fault s a m.
Proof.
 induction j as [|h IH];intros L R;[discriminate|]. destruct h as [|h];[discriminate|].
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 cbn [MatchRobPath.rob GprOrigin.replay]. unfold at_cycle.
 rewrite (GprOriginMatch.same _ _ _ R).
 destruct (flag _ PhysicalGuard.running);[|discriminate].
 destruct (flag _ (id (MatchWrite.enable r)));[|exact (IH P R)].
 unfold MatchRobPath.request,GprOrigin.packet_at,WbRobOrigin.choice,at_cycle.
 destruct (MatchMux.chosen _ _) as [u|] eqn:U;[|discriminate].
 destruct (MatchRobPath.selected _ _ _ U) as [I B].
 destruct (rename_time _ _ _) as [t|] eqn:T;[|discriminate].
 intro Q. injection Q as <- <-.
 pose proof (rename _ _ _ _ _ _ P I T) as F. unfold wb,in_key in F. rewrite B in F. exact F.
Qed.
Theorem direct init env s j i a m :
 DutTrace.legal init env s j -> (i<8)%nat ->
 Z.to_nat (MatchRead.robid (fst(s j)) i)=RobPhysical.index (fst(s j)) i ->
 MatchRobPath.retired env s j i=Some (a,m) ->
 MatchDiagVa.rob_fault (fst(s j)) i=StqWrite.cut (Bus.word (fst(s a)) (MatchDecodeBus.queue_key m)) 10 1.
Proof.
 intros L I Id R. destruct (MatchRobPath.bounds _ _ _ _ _ _ R) as [_ B].
 destruct j as [|j];[lia|].
 change (StqWrite.cut (word (fst(s(S j))) (Dest.row i)) 15 1=queued_fault s a m).
 rewrite (StqFastTypePf.read _ _ _ _ _ L I).
 unfold MatchRobPath.retired,at_cycle in R. rewrite Id in R.
 destruct (nth_error MatchHistory.rows _) as [r|] eqn:H;[|discriminate].
 exact (packet _ _ _ _ _ _ _ _ L H R).
Qed.
Theorem retired init env s j i a m :
 DutTrace.legal init env s j -> (i<8)%nat -> MatchDiagJoint.active env j (fst(s j)) i ->
 StqFastTypeQNoA.rv32im s j -> MatchRobPath.retired env s j i=Some (a,m) ->
 MatchDiagVa.rob_fault (fst(s j)) i=StqWrite.cut (Bus.word (fst(s a)) (MatchDecodeBus.queue_key m)) 10 1.
Proof.
 intros L I [_ V] N R. apply (direct _ _ _ _ _ _ _ L I);[|exact R].
 destruct (MatchRobPath.bounds _ _ _ _ _ _ R) as [_ B]. destruct j as [|j];[lia|].
 pose proof (proj1 (RobPort.coordinates _ _ (RobCursor.on_trace _ _ _ _ L) I)) as J.
 rewrite (GprOriginLink.row_id _ _ _ _ _ L I),(GprOriginCommit.occupied _ _ _ _ (RobPhysical.index (fst(s(S j))) i) L J);[apply Nat2Z.id|].
 apply (RobHistory.resident_source _ _ _ _ _ L ltac:(lia) (SharedIssue.redirects _ _ _ _ L
   (or_intror (FrontRetired.history _ _ _ _ L N)))).
 split;[exact J|]. exists (Z.of_nat i). split;[|symmetry;apply RobProgress.index].
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 split;[lia|exact (RobCapacity.within_window _ _ H i I V)].
Qed.
End PipelineRobFault.
