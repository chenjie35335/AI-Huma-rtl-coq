From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutBus HumaDutStqFastTypeQBDSample HumaDutStqFastTypeQBDVersion
 HumaDutStqFastTypeQBDTag HumaDutWbRobRetained HumaDutCsrPathIqByIssue HumaDutCsrPathIqByVersion
 HumaDutCsrPathIqFpFlow HumaDutRobDoneEnqueue.
Import Bus StqFastTypeQBDSample WbRobRetained.
From Huma Require Import HumaDutStqFastTypeQBWakeCsrRegs HumaDutStqFastTypeQBOrigin
 HumaDutStqFastTypeQBDLookup HumaDutCsrPathOldMove HumaDutEdge HumaDutCapture HumaDutCsrPathIqRs1 HumaDutNpcDeepLdIqWakeRules.
Module StqFastTypeQBWakeCsrRead.
Lemma source init env s t m b :
 DutTrace.legal init env s (S t) -> RobEnqueue.active (fst(s(S t))) m ->
 let v:=word (fst(s(S t))) (NpcDeepLdIqWakeRules.source b m) in v<>0 ->
 exists d p r,sampling env s (S t) m d p /\ 0<r<32 /\
 v=StqFastTypeQBDVersion.read_at (fst(s p)) m r.
Proof.
 intros U A v NZ. pose proof (proj1 A) as I.
 destruct (StqFastTypeQBOrigin.dispatch _ _ _ _ _ U ltac:(lia) A) as (d&D&_).
 destruct (held _ _ _ _ _ _ U I D) as (p&W&Y).
 pose proof (proj1 W) as T. destruct p as [|p];[lia|].
 pose proof (prefix _ _ _ _ (S p) U ltac:(lia)) as P.
 assert (R:forall r, 0<=r<32 -> v=StqFastTypeQBDVersion.read_at (fst(s(S p))) m r ->
    exists d0 p0 r0,sampling env s (S t) m d0 p0 /\ 0<r0<32 /\
    v=StqFastTypeQBDVersion.read_at (fst(s p0)) m r0).
 { intros r B E. exists d,(S p),r. split;[exact W|]. split;[|exact E].
   destruct (Z.eq_dec r 0);[subst r;rewrite (StqFastTypeQBDVersion.zero _ _ _ _ _ P ltac:(lia) I) in E;contradiction|lia]. }
 unfold v. destruct b.
 - pose proof (StqFastTypeQBWakeCsrRegs.decoded _ _ _ _ _ P I) as X. apply (R _ X).
   change (StqFastTypeQBDTag.tag s (S t) m=StqFastTypeQBDVersion.read_at (fst(s(S p))) m (StqFastTypeQBDLookup.rd (fst(s(S p))) m)). rewrite Y,(StqFastTypeQBDVersion.version _ _ _ _ _ _ _ U A W ltac:(lia)).
   pose proof (CsrPathIqFpFlow.decoded _ _ _ _ _ CsrPathIqFpFlow.B P I) as No. cbn [CsrPathIqFpFlow.dec] in No. rewrite No. reflexivity.
 - apply (R _ (CsrPathOldMove.decoded _ _ _ _ _ P I)).
   destruct (DutEdge.at_edge _ _ _ _ U) as [g [H Up]].
   assert (Eq:word (fst(s(S t))) (CsrPathIqRs1.ren m)=CsrPathIqRs1.db (fst(s(S p))) m).
   { exact (eq_trans (Capture.capture _ _ _ H Up _ _ _ (proj2 (proj2 (CsrPathIqRs1.layout _ I))))
       (proj1 (CsrPathIqByIssue.held _ _ _ _ _ _ _ U I W))). }
   unfold v,NpcDeepLdIqWakeRules.source. cbv iota. rewrite Eq,(CsrPathIqByVersion.version _ _ _ _ _ _ _ U A W).
   unfold CsrPathIqByVersion.floating.
   pose proof (CsrPathIqFpFlow.decoded _ _ _ _ _ CsrPathIqFpFlow.A P I) as No. cbn [CsrPathIqFpFlow.dec] in No. rewrite No. reflexivity.
Qed.
End StqFastTypeQBWakeCsrRead.
