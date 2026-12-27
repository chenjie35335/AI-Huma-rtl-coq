From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero.
Import Bus LoadLogic ReadZero.

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutMatchTree.

From Huma Require Import HumaDutGprIqMask HumaDutNpcDeepIqLayout HumaDutNpcDeepIqRead
 HumaDutNpcDeepIqWrite HumaDutNpcDeepIqStage HumaDutNpcDeepIqActive HumaDutNpcDeepIqEdge
 HumaDutGprOpIqPacket HumaDutNpcDeepIqRoute HumaDutNpcDeepIqTree HumaDutRobDoneIssueData.
From Huma Require Import HumaDutPipelineIssue.
Module NpcDeepIqHistory.
Import WbRobRetained NpcDeepIqLayout GprIqMask NpcDeepIqStage NpcDeepIqEdge.
Lemma trans u v w : same u v -> same v w -> same u w.
Proof. intros A B p. exact (eq_trans (A p) (B p)). Qed.
Definition bound := PipelineIssue.bound 32 active.
Lemma keep init env s t j i :
  DutTrace.legal init env s j -> bound s t j i ->
  (forall q,(S t<=q<j)%nat -> flag (fst(s q)) PhysicalGuard.running=true) ->
  same (held (fst(s j)) i) (held (fst(s (S(S t)))) i).
Proof.
 exact (PipelineIssue.keep 32 held active (fun i=>id (fresh i)) 
   same ltac:(intro;unfold same;auto) trans NpcDeepIqEdge.step init env s t j i).
Qed.
Definition idx (l:bool):=if l then 1%nat else 0%nat.
Definition path (s:nat->IFF) t m j l :=
 exists i p, bound s t j i /\ (m<8)%nat /\
   NpcDeepIqRoute.owns (fst(s (S t))) m p /\
   owner (fst(s(S t))) (put i) 5 p /\ owner (fst(s j)) (take (idx l)) 32 i.
Lemma port_eq p : (p<5)%nat -> port p=NpcDeepIqRoute.port p.
Proof. intro P. do 5 (destruct p;[reflexivity|]);lia. Qed.
Lemma showChannel l : RobIssueData.channel l=arg (idx l). Proof. destruct l;reflexivity. Qed.
Lemma idxBound l : (idx l<2)%nat. Proof. destruct l;cbn;lia. Qed.
Theorem arrived init env s t m j l :
 DutTrace.legal init env s j ->
 (forall q,(S t<=q<j)%nat -> flag (fst (s q)) PhysicalGuard.running=true) ->
 path s t m j l -> same (word (fst(s j)) (RobIssueData.channel l))
  (GprOpIqPacket.payload (MatchTree.contents (fst(s (S t))) (NpcDeepIqTree.bus m))).
Proof.
 intros L Run (i&p&B&M&O&Put&Take).
 pose proof (PipelineIssue.transfer 32 5 2 held active (fun i=>id (fresh i)) 
   NpcDeepIqLayout.port arg put take same ltac:(intro;unfold same;auto) trans NpcDeepIqEdge.step
   NpcDeepIqActive.fire NpcDeepIqWrite.write NpcDeepIqRead.read
   init env s t j i p (idx l) L Run B (idxBound l) Put Take) as C.
 rewrite (port_eq _ (proj1 O)) in C. rewrite (showChannel l).
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(pose proof (proj1 B);lia))) as [d H].
 rewrite (NpcDeepIqRoute.forwarded _ _ H _ _ M O) in C.
 exact C.
Qed.
End NpcDeepIqHistory.
