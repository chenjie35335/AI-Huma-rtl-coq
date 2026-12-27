From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge.
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus LoadLogic.

From Huma Require Import HumaDutCsrNormalIssue HumaDutCsrNormalSlotMux.

From Huma Require Import HumaDutStqDataTag HumaDutCsrPathRowIssue HumaDutCsrPathSerialFirst
 HumaDutCsrPathSerialType.

From Huma Require Import HumaDutGprIqLayout HumaDutGprIqOneHot.
From Huma Require Import HumaDutNpcDeepLdIqWakeEdge HumaDutNpcDeepLdIqWakeHistory HumaDutNpcDeepLdIqWakeAsk
 HumaDutPipelineHeldWait HumaDutPipelineHeldAsk HumaDutPipelineHeldMask HumaDutGprOpIqRoute HumaDutGprOpIqTree.
From Huma Require Import HumaDutRobDoneEnqueue HumaDutGprIqOneHot HumaDutReclaim HumaDutPc HumaDutMatchExtract.
From Huma Require Import HumaDutNpcDeepLdIqWake HumaDutNpcDeepLdIqWakeBus HumaDutNpcDeepLdIqWakeRules
 HumaDutCsrPathIqSrcRead HumaDutCsrPathIqSrc HumaDutCsrPathIqSrcFf HumaDutGprIqRead.
Module PipelineHeldBirth.
Import CsrPathRowIssue CsrNormalSlotMux StqDataTag.
Lemma proved init env s t p r :
 DutTrace.legal init env s (S p) -> load (fst(s(S p)))=true -> entry s t (S p) O O ->
 (S t<p)%nat -> NpcDeepLdIqWakeEdge.waiting r (fst(s p)) O=true ->
 exists m,RobEnqueue.active (fst(s(S t))) m /\ RobEnqueue.rank (fst(s(S t))) m=0 /\
 flag (fst(s(S t))) (NpcDeepLdIqWakeHistory.blocked r m)=true /\
 NpcDeepLdIqWakeBus.tag r (fst(s p)) O=word (fst(s(S t))) (NpcDeepLdIqWakeRules.source r m).
Proof.
 intros L Load [[T [I U]] [F A]] Q0 Wait.
 destruct (Frame.at_edge _ _ _ _ L) as [d D].
 pose proof (eq_trans (eq_sym (CsrNormalIssue.accepted _ _ D)) Load) as E.
 destruct (CsrPathRowIssue.issued _ _ _ _ O L ltac:(lia) ltac:(lia)
    (proj1 (proj1 (andb_true_iff _ _) E))) as (b&m&[h [[[B [W V]] [R X]] P]]&G&Y&_&Run).
 pose proof (proj2 (GprIqOneHot.selected _ _ O O D ltac:(lia) I A) h W) as Z.
 rewrite X in Z. destruct (Nat.eqb_spec O h) as [<-|];[|discriminate].
 assert (Q:b=t).
 { destruct (Nat.lt_trichotomy b t) as [K|[K|K]];[|exact K|].
   - rewrite (V (S t) ltac:(lia)) in F. discriminate.
   - rewrite (U (S b) ltac:(lia)) in R. discriminate. }
 subst b.
 destruct (CsrPathSerialType.sent _ _ _ t m (S p) L ltac:(lia) (proj1 Y)
    (fun q V0=>proj2 (proj2 (Run q V0))) G Load) as [Op _].
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(lia))) as [f J].
 exists m. split;[exact Y|]. split;[exact (proj2 (CsrPathSerialFirst.first _ _ J _ Y Op))|].
 pose proof (PipelineHeldWait.held init env s p t r (DutEdge.previous _ _ _ _ L)
   Q0 ltac:(intros;apply U;lia) ltac:(intros r0 B0;exact (proj1 (Run r0 ltac:(lia)))) F Wait) as Born.
 split.
 2:{
   destruct (CsrPathIqSrcRead.issued _ _ _ _ _ _ _ L (proj1 Y)
     (fun q V0=>proj2 (proj2 (Run q V0))) G) as (T1&T2&_).
   assert (Tag:MatchExtract.cut (word (fst(s(S p))) (GprIqLayout.arg O)) (NpcDeepLdIqWake.tagoff r) 7=
    word (fst(s(S t))) (NpcDeepLdIqWakeRules.source r m)) by (destruct r;[exact T2|exact T1]).
   rewrite (GprIqRead.read _ _ O O D ltac:(lia) (GprIqOneHot.selected _ _ O O D ltac:(lia) I A)) in Tag.
   destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [g H].
   rewrite (NpcDeepLdIqWake.held_at _ _ _ _ H I),<-Tag.
   pose proof (CsrPathIqSrc.step _ _ _ _ _ L I (proj2 (proj2 (Run p ltac:(lia))))) as Step.
   rewrite (U p ltac:(lia)) in Step. symmetry.
   destruct r;[exact (Step CsrPathIqSrcFf.Tag2)|exact (Step CsrPathIqSrcFf.Tag1)].
 }
 destruct G as (h&l&j&[_ [I0 _]]&U0&K&W0&Put&Take).
 assert (J0:j=O) by (do 6 (destruct j;[first [reflexivity|discriminate K]|]);lia). subst j.
 pose proof (proj2 (GprIqOneHot.selected _ _ O O D ltac:(lia) I A) h I0) as One.
 rewrite Take in One. destruct (Nat.eqb_spec O h) as [<-|];[|discriminate].
 pose proof (PipelineHeldMask.chosen _ _ O r _ J I (proj1 W0) Put Born) as Ask.
 pose proof (proj1 (proj2 (PipelineHeldAsk.ask _ _ _ _ J (proj1 W0) Ask))) as Idle.
 rewrite (NpcDeepLdIqWakeAsk.port _ _ (proj1 W0)),(GprOpIqRoute.forwarded _ _ J _ _ (proj1 Y) W0) in Idle.
 destruct (NpcDeepLdIqWakeHistory.position r m (proj1 Y)) as [S0 K0].
 pose proof (GprOpIqTree.well_bus _ (proj1 Y)) as Well. pose proof (proj1 (GprOpIqTree.wires _ (proj1 Y))) as Size.
 assert (Range:0<=NpcDeepLdIqWakeAsk.busy r /\ NpcDeepLdIqWakeAsk.busy r+1<=168)
   by (destruct r;cbn [NpcDeepLdIqWakeAsk.busy];lia).
 pose proof (MatchExtract.full _ _ _ (NpcDeepLdIqWakeAsk.busy r) 1 _ J Well ltac:(lia) ltac:(lia)
    ltac:(lia) S0 (proj1 (PhysicalPc.get _ _ J _ _ _ _ K0))) as Z0.
 rewrite <-Reclaim.extract in Idle by lia. unfold flag. rewrite <-Z0. exact Idle.
Qed.
Lemma busy init env s t p r :
 DutTrace.legal init env s (S p) -> load (fst(s(S p)))=true -> entry s t (S p) O O ->
 (S t<p)%nat -> NpcDeepLdIqWakeEdge.waiting r (fst(s p)) O=true ->
 exists m,RobEnqueue.active (fst(s(S t))) m /\ RobEnqueue.rank (fst(s(S t))) m=0 /\
 flag (fst(s(S t))) (NpcDeepLdIqWakeHistory.blocked r m)=true.
Proof.
 intros L F E T W. destruct (proved _ _ _ _ _ r L F E T W) as (m&A&B&C&_).
 exists m;auto.
Qed.
End PipelineHeldBirth.
