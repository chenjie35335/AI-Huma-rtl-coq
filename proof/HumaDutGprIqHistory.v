From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaDutGuard.
From coqutil.Z Require Import BitOps.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero.
Import LoadLogic ReadZero.

From Huma Require Import HumaDutWbRobOwner HumaDutWbRobRetained.

From Huma Require Import HumaDutWbRobHistory.

From Huma Require Import HumaDutWbRobNonzero.
From Huma Require Import HumaDutGprIqMask HumaDutGprIqLayout HumaDutGprIqRead HumaDutGprIqWrite
 HumaDutGprIqStage HumaDutGprIqActive HumaDutGprIqEdge HumaDutGprOpIqPacket HumaDutGprOpIqRoute
 HumaDutGprOpIq.
From Huma Require Import HumaDutPipelineIssue.
Module GprIqHistory.
Import WbRobRetained GprIqLayout GprIqMask GprIqStage GprOpIqPacket.
Lemma trans u v w : same u v -> same v w -> same u w.
Proof. intros (A&B&C&D) (E&F&G&H). unfold same. now rewrite A,B,C,D. Qed.
Definition bound := PipelineIssue.bound 64 active.
Lemma keep init env s t j i :
  DutTrace.legal init env s j -> bound s t j i ->
  (forall q,(S t<=q<j)%nat -> flag (fst(s q)) PhysicalGuard.running=true) ->
  same (held (fst(s j)) i) (held (fst(s (S(S t)))) i).
Proof.
 exact (PipelineIssue.keep 64 held active (fun i=>id (fresh i)) 
   same ltac:(intro;unfold same;auto) trans GprIqEdge.step init env s t j i).
Qed.
Definition route : GprOpIq.packet_condition := fun s t m j k =>
 exists i p l, bound s t j i /\ (l<6)%nat /\ k=arg l /\
   GprOpIqRoute.owns (fst(s (S t))) m p /\
   owner (fst(s(S t))) (put i) 7 p /\ owner (fst(s j)) (take l) 64 i.
Lemma arrived init env s t m j k :
 DutTrace.legal init env s j ->
 (forall q,(S t<=q<j)%nat -> flag (fst (s q)) PhysicalGuard.running=true) ->
 route s t m j k -> GprOpIq.arrived s t m j k.
Proof.
 intros L Run (i&p&l&B&L6&->&O&Put&Take). exists p. split;[exact O|].
 pose proof (PipelineIssue.transfer 64 7 6 held active (fun i=>id (fresh i)) 
   GprOpIqRoute.port arg put take same ltac:(intro;unfold same;auto) trans GprIqEdge.step
   GprIqActive.fire GprIqWrite.write GprIqRead.read
   init env s t j i p l L Run B L6 Put Take) as C.
 exact C.
Qed.
Lemma running init env s k n t m :
 DutTrace.legal init env s k -> (n<128)%nat ->
 WbRobNonzero.allocated_lane s k n t m ->
 recorded_tag (fst(s k)) n<>0 ->
 forall q,(S t<=q<k)%nat -> flag (fst(s q)) PhysicalGuard.running=true.
Proof.
 intros L N [[T [A U]] _] NZ q B. destruct (Nat.eq_dec q (S t)) as [E|D].
 - subst q. exact (proj1 (WbRobOwner.preserved _ _ _ _ _ _ L N T A U NZ)).
 - exact (proj2 (WbRobHistory.tags _ _ _ _ _ _ L T N U NZ) q ltac:(lia)).
Qed.
End GprIqHistory.
