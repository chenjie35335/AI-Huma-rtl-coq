From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutRobDoneBase.

From Huma Require Import HumaDutWbRobRetained HumaDutRobDonePhysical HumaDutRobDoneCursor.
From Huma Require Import HumaDutWbRobEdge.
From Huma Require Import HumaDutMatchDecodeBus HumaDutWbRobEnqueue HumaDutRobDoneEnqueue.

From Huma Require Import HumaDutMatchPath.

From Huma Require Import HumaDutStqUpdate.

From Huma Require Import HumaDutRobDoneProgress.
From Huma Require Import HumaDutStqFastTypeQIssue HumaDutStqFastTypeQPlain.

From Huma Require Import HumaDutRobDoneDispatch.

From Huma Require Import HumaDutWbRobEnqueue.

From Huma Require Import HumaDutStqFastTypeQIssue.

From Huma Require Import HumaDutNpcDeepJalFront.
From Huma Require Import HumaDutRobDoneProgress HumaDutRobDonePhysical HumaDutNpcDeepLifeWindow.
From Huma Require Import HumaDutNpcDeepLifeWindow.
From Huma Require Import HumaDutWbRobEnqueue.
From Huma Require Import HumaDutWbRobEdge.

From Huma Require Import HumaDutMatchPath HumaDutWbRobEnqueue.

From Huma Require Import HumaDutStqFastTypeQBPayload HumaDutStqStaStage HumaDutStqStaFields
 HumaDutStqDataIssue.
From Huma Require Import HumaDutStqFastTypeQBPayloadAge.

From Huma Require Import HumaDutStqFastTypeQBPayloadControl.

From Huma Require Import HumaDutStqFastTypeQBWidthHistory HumaDutStqFastTypeAmoCause.

From Huma Require Import HumaDutRobDoneDispatch.

From Huma Require Import HumaDutStqFastTypeQBSingleUnique.
From Huma Require Import HumaDutStqFastTypeQBSingleControl HumaDutStqFastTypeQBSingleLife
 HumaDutStqFastTypeQBSingleRead HumaDutNpcDeepLifeWindow HumaDutRobDoneProgress.

From Huma Require Import HumaDutStqFastTypeAmoCause.
From Huma Require Import HumaDutStqFastTypeQBSingleRead HumaDutStqFastTypeQBSingleLife
 HumaDutStqFastTypeAmoCause.
From Huma Require Import HumaDutStqFastTypeQBSingleSurvive HumaDutNpcDeepLifeWindow
 HumaDutRobDoneProgress HumaDutStqFastTypeQBSingleLife HumaDutStqFastTypeQBSingleRead.
From Huma Require Import HumaDutStqFastTypeQBSingleExit HumaDutStqFastTypeQBSingleSurvive.
From Huma Require Import HumaDutStqFastTypeQBSingleEvent HumaDutStqFastTypeQBSingleControl
 HumaDutStqFastTypeQBSingleExit HumaDutStqFastTypeQBSingleUnique HumaDutStqFastTypeQBSingleSurvive
 HumaDutStqFastTypeQBSingleRead HumaDutStqFastTypeQBSingleLife HumaDutStqFastTypeAmoCause
 HumaDutNpcDeepLifeWindow.
From Huma Require Import HumaDutStqFastTypeQBUnited.
Module StqFastTypeQBSingleClosed.

Import StqFastTypeQBPayload StqFastTypeQBPayloadAge StqFastTypeQBWidthHistory WbRobRetained NpcDeepLifeWindow.
Local Opaque StqUpdate.port_at StqUpdate.all StqStaReplay.winner StqDataIssue.selected_port.
Lemma prior start env s j t k m p n a :
 DutTrace.legal start env s j -> (S t<a<=m)%nat -> (m<j)%nat ->
 StqFastTypeQPlain.no_atomic s j -> StqFastTypeQBUnited.pending env s j ->
 StqStaStage.member_port p -> MatchDecodeBus.powered (env m)=true -> routed env s m p t k ->
 RobDispatch.index (fst(s(S t))) k=Z.of_nat n -> WbRobEdge.replaced (fst(s a)) n=true ->
 exists q h,(S t<q<a)%nat /\ span env s q h (S t) k /\ StqFastTypeQBPayloadControl.present (sta env s q h) (S t) q.
Proof.
 intros L M J N0 F P Power X E Y0. pose proof X as (i&I&R&U&K&D).
 pose proof (prefix _ _ _ _ m L ltac:(lia)) as O.
 destruct (Frame.at_edge _ _ _ _ O) as [d H].
 pose proof (StqFastTypeQBSingleRead.current _ _ _ _ H (proj1 (StqFastTypeAmoCause.index _ P)) I R) as V.
 pose proof (StqFastTypeQBSingleLife.duration _ _ _ _ _ _ O I U V) as Run.
 destruct (Frame.at_edge _ _ _ _ (MatchPath.earlier _ _ _ _ (S t) O ltac:(lia))) as [f G].
 pose proof (proj1 (StqFastTypeQIssue.issue _ _ _ _ G K D)) as A.
 destruct (RobEnqueue.position _ _ G _ A) as [_ Y].
 pose proof (eq_trans (eq_sym Y) E) as Z.
 assert (N:(n<128)%nat).
 { unfold RobEnqueue.target,RobProgress.address in Z.
   pose proof (Z.mod_pos_bound (RobCursor.head (fst(s(S t)))+(Done.count (fst(s(S t)))+RobEnqueue.rank (fst(s(S t))) k)) 128 ltac:(lia)). lia. }

 destruct (StqFastTypeQBSingleSurvive.branch _ _ _ _ L N0 F) as [B Gr].
 assert (V0:WbRobEnqueue.targets (fst(s(S t))) n k) by exact (conj A E).
 pose proof (prefix _ _ _ _ (S m) L ltac:(lia)) as M0.
 assert (M1:(S t<m)%nat) by lia.

 assert (Last:MatchDecodeBus.powered (env a)=true).
 { destruct (Nat.eq_dec a m) as [->|A0];[exact Power|exact (proj1 (Run a ltac:(lia)))]. }
 pose proof (prefix _ _ _ _ a L ltac:(lia)) as LA.
 destruct (StqFastTypeQBSingleExit.path _ _ _ (S t) a k n LA ltac:(lia) N V0
    ltac:(intros;apply Run;lia) Last
    ltac:(intros q Q0 U0;exact (StqFastTypeQBSingleSurvive.survives _ _ _ _ _ _ _ _ _ q L J B Gr P X V0 ltac:(lia) U0)))
    as [(q&Q&R0)|C].
 - destruct (StqFastTypeQBSingleEvent.event _ _ _ q n t k i (prefix _ _ _ _ (S q) L ltac:(lia))
      ltac:(intros x y M2;apply N0;lia) ltac:(intros x M2;apply F;lia) R0 K D) as (h&W).
   exists q,h. exact (conj Q W).
 - pose proof (proj2 (proj2 (proj2 (proj1 (proj2 C) (a-1)%nat ltac:(lia))))) as Live.
   replace (S (a-1)) with a in Live by lia.
   rewrite (occupied _ _ _ a n (prefix _ _ _ _ (S a) L ltac:(lia)) ltac:(lia) Live N) in Y0. discriminate.
Qed.
Theorem history start env s j :
 DutTrace.legal start env s j -> StqFastTypeQPlain.no_atomic s j -> StqFastTypeQBUnited.pending env s j ->
 forall i,StqFastTypeQBSingleControl.history env s j i.
Proof.
 induction j as [j IH] using lt_wf_ind.
 intros L N F i a b B m p M W P T Z t k X st C E.
 destruct (le_lt_dec a (S t)) as [U|U];[exact U|exfalso].
 destruct (prior _ _ _ _ t k m p (RobPhysical.index (fst(s j)) i) a L ltac:(lia) ltac:(lia)
    N F P (proj1 T) X E (proj1 (proj2 (proj1 B)))) as (q&h&Q&B0&r&w&I&A).
 destruct r as [|r];[lia|].
 pose proof (prefix _ _ _ _ q L ltac:(lia)) as O.
 assert (N0:StqFastTypeQPlain.no_atomic s q) by (intros x y M2;apply N;lia).
 assert (F0:StqFastTypeQBUnited.pending env s q) by (intros x M2;apply F;lia).
 pose proof (IH q ltac:(lia) O N0 F0 h (S t) k B0) as Fresh.
 destruct (StqFastTypeQBSingleUnique.actual _ _ _ _ _ _ _ r w O N0 B0 Fresh ltac:(lia) A) as (P0&T0&u&V&Y).
 assert (u=t) by lia. subst u.
 exact (StqFastTypeQBSingleUnique.once _ _ _ _ _ r m w p (prefix _ _ _ _ m L ltac:(lia))
    ltac:(lia) P0 T0 P Y X).
Qed.
End StqFastTypeQBSingleClosed.
