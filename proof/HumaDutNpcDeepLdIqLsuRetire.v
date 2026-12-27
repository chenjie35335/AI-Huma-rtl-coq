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
From Huma Require Import HumaDutLoadCore.
Import LoadLogic.

From Huma Require Import HumaDutStateNextProducer.
From Huma Require Import HumaDutLdOwnerRead.
From Huma Require Import HumaDutStqFastTypeQPlain HumaDutNpcDeepLdWindow.
From Huma Require Import HumaDutNpcDeepLdIqLsuSticky.
From Huma Require Import HumaDutNpcDeepLdIqLsuCause HumaDutRobDoneHistory HumaDutRobDonePhysical
 HumaDutRobFlags HumaDutPriority HumaDutEdge.
From Huma Require Import HumaDutNpcDeepLdIqLsuAlarm HumaDutCsrPathIqFault HumaDutStqFastTypeRetire
 HumaDutResult HumaDutRobDoneSpan HumaDutRobDone HumaDutCsrIrq HumaDutReadRoute.
Module NpcDeepLdIqLsuRetire.
Import NpcDeepLdIqLsuSticky NpcDeepLdWindow.
Lemma clear init env s j i : DutTrace.legal init env s (S j) ->
 let st:=fst(s j) in Priority.event (env j) (env (S j)) st i ->
 flag st 89879=false \/ (S i<RobSpan.count st)%nat -> RobFlags.on st i 5=false.
Proof.
 intros L st E W.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H]. fold st in H.
 destruct (RobSpan.spec d st H) as [B Q].
 pose proof (proj1 (Q i) (proj2 (proj2 E))) as V.
 assert (I:(i<8)%nat) by lia.
 destruct (RobDone.single st) eqn:R.
 - rewrite (CsrPathIqFault.alone d st H R) in W,V. replace i with O in * by lia. destruct W as [F|F];[|lia].
   destruct (RobFlags.on st 0 5) eqn:Fl;[|reflexivity].
   pose proof (StqFastTypeRetire.gates d st O StqFastTypeRetire.ctrl H I ltac:(vm_compute;repeat constructor)) as D.
   change (Result.id (StqFastTypeRetire.result StqFastTypeRetire.ctrl)) with 89876 in D.
   rewrite Fl,orb_true_r in D.
   pose proof (tap_bit _ _ H 89876 268 463 ltac:(vm_compute;auto)) as Y. rewrite D in Y.
   pose proof (proj1 (CsrIrq.actual _ _ H)) as G.
   pose proof (CsrIrq.lor d st H 58454 286 41 58447 58453 _ _ ltac:(vm_compute;reflexivity) G
    (tap_bit _ _ H 58453 279 522 ltac:(vm_compute;auto))) as K.
   unfold RobDone.single in R. rewrite R in K.
   pose proof (CsrIrq.lor d st H 89878 269 585 89876 58447 _ _ ltac:(vm_compute;reflexivity) Y G) as X.
   pose proof (CsrIrq.land d st H 89879 287 110 58454 89878 _ _ ltac:(vm_compute;reflexivity) K X) as Z.
   rewrite (ReadRoute.bit_value _ _ _ _ Z) in F. discriminate.
 - destruct (RobDone.event _ _ _ _ _ L E) as (_ & _ & _ & _ & M & _).
   destruct (proj2 (M R) i (Nat.le_refl i)) as [[[_ F] _] _].
   destruct (StqFastTypeRetire.pins i I) as [A U]. fold st in F.
   rewrite <-U,(StqFastTypeRetire.gates d st _ _ H I A) in F. exact (proj2 (proj1 (orb_false_iff _ _) F)).
Qed.
Theorem replay init env s j i n a u q v z :
 DutTrace.legal init env s (S j) -> StqFastTypeQPlain.no_atomic s (S j) ->
 Priority.event (env j) (env (S j)) (fst(s j)) i ->
 flag (fst(s j)) 89879=false \/ (S i<RobSpan.count (fst(s j)))%nat ->
 n=RobPhysical.index (fst(s j)) i -> RobHistory.continuous env s a j n ->
 (a<u<j)%nat -> StateNextProducer.mem_result (fst(s u)) n v z ->
 0<=q<64 -> present s q u=true -> LdOwnerRead.index (fst(s u)) q=Z.of_nat n ->
 second (fst(s u)) q=true -> vio (fst(s u)) q=false.
Proof.
 intros L N E W X A I M Q P T S0.
 pose proof (NpcDeepLdIqLsuAlarm.silent _ _ _ _ _ _ _ L E X A (clear _ _ _ _ _ L E W) u I) as F.
 pose proof (NpcDeepLdIqLsuCause.recover _ _ _ _ u _ _ _ _ L N ltac:(lia) M Q P T S0) as K.
 destruct (vio _ _) eqn:B;[specialize (K eq_refl);congruence|reflexivity].
Qed.
End NpcDeepLdIqLsuRetire.
