From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
Import ReadZero.

From Huma Require Import HumaDutLoadCore HumaDutReadRoute HumaDutCsrIrq HumaDutArbKill.
Import LoadLogic ReadZero.
From Huma Require Import HumaDutBus HumaDutGuard.
Import Bus.
From Huma Require Import HumaDutStore.
Import NativeStore.

From Huma Require Import HumaDutStqFastTypeQBWakeDemand.

From Huma Require Import HumaDutPipelineHeldFirst HumaDutPipelineHeldBirth
 HumaDutNpcDeepLdIqWakeRules HumaDutNpcDeepLdIqWakeEdge HumaDutRobDoneEnqueue
 HumaDutCsrNormalSlotMux HumaDutCsrPathRowIssue HumaDutTrace HumaDutWbRobRetained.
From Huma Require Import HumaDutNpcDeepLdIqWakeBus.
Module PipelineHeldSleep.
Import StqFastTypeQBWakeDemand NpcDeepLdIqWakeRules.
Lemma blocked_now d st u b : observed d st -> (b<8)%nat ->
 let x:=entry u b in old st x=false ->
 flag st (blocked u b)=true -> asleep st (word st (source u b))=true.
Proof.
 intros H I x U Y.
 destruct (pins u _ I) as (R&_&E&A&P&V&W&D&B&C&J&G).
 fold x in R,E,A,P,V,W,D,B,C,J,G.
 pose proof (ArbKill.invert _ _ H _ _ _ _ _ B (tap_bit _ _ H _ _ _ P)) as L0.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ C (tap_bit _ _ H _ _ _ (width_of _ _ _ D)) L0) as M.
 assert (O:ev d st (line_ x)=value 1 (Z.b2z (old st x))).
 { unfold line_,old. destruct (raw x) as [r|];[exact (tap_bit _ _ H _ _ _ W)|reflexivity]. }
 assert (S0:PhysicalGuard.read d st (id (any_ x))
              ((flag st (id (asked x)) && negb (flag st (id (pulse x)))) || old st x)).
 { apply (compute _ _ H _ _ _ _ _ _ J).
   unfold ev,RV.resize,RV.cast,op,node. cbn [evalExpr]. unfold ev in O. unfold PhysicalGuard.read in M.
   rewrite M,O. destruct (flag st (id (asked x)) && negb (flag st (id (pulse x)))),(old st x);reflexivity. }
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ G (tap_bit _ _ H _ _ _ A) S0) as F.
 rewrite <-R,(ReadRoute.bit_value _ _ _ _ F),U,orb_false_r,!andb_true_iff in Y.
 rewrite (table _ _ _ _ H V D),E in Y. tauto.
Qed.
Lemma proved init env s t p r :
 DutTrace.legal init env s (S p) -> CsrNormalSlotMux.load (fst(s(S p)))=true -> CsrPathRowIssue.entry s t (S p) O O ->
 (S t<p)%nat -> NpcDeepLdIqWakeEdge.waiting r (fst(s p)) O=true ->
 exists m,RobEnqueue.active (fst(s(S t))) m /\ RobEnqueue.rank (fst(s(S t))) m=0 /\
 asleep (fst(s(S t))) (word (fst(s(S t))) (source r m))=true /\
 NpcDeepLdIqWakeBus.tag r (fst(s p)) O=word (fst(s(S t))) (source r m).
Proof.
 intros L F E T X. destruct (PipelineHeldBirth.proved _ _ _ _ _ r L F E T X) as (m&A&B&C&G).
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S t) L ltac:(lia))) as [d H].
 exists m. split;[exact A|]. split;[exact B|]. split;[|exact G].
 exact (blocked_now _ _ _ _ H (proj1 A) (PipelineHeldFirst.first _ _ _ _ H A B) C).
Qed.
Lemma busy init env s t p r :
 DutTrace.legal init env s (S p) -> CsrNormalSlotMux.load (fst(s(S p)))=true -> CsrPathRowIssue.entry s t (S p) O O ->
 (S t<p)%nat -> NpcDeepLdIqWakeEdge.waiting r (fst(s p)) O=true ->
 exists m,RobEnqueue.active (fst(s(S t))) m /\ RobEnqueue.rank (fst(s(S t))) m=0 /\
 asleep (fst(s(S t))) (word (fst(s(S t))) (source r m))=true.
Proof.
 intros L F E T W. destruct (proved _ _ _ _ _ r L F E T W) as (m&A&B&C&_).
 exists m;auto.
Qed.
End PipelineHeldSleep.
