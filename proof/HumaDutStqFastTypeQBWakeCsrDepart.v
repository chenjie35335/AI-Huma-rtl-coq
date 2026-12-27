From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutLoadCore HumaDutReadRoute HumaDutCsrIrq.
Import LoadLogic.
From Huma Require Import HumaDutBus HumaDutTrace HumaDutEdge HumaDutMatchDecodeBus.
From Huma Require Import HumaDutNpcDeepLdIqWakeReady HumaDutGprIqStage HumaDutGprIqLayout.
Import Bus.
From Huma Require Import HumaDutStqFastTypeQBWakeCsrReady.
From Huma Require Import HumaDutNpcDeepLdIqWakeEdge HumaDutNpcDeepLdIqWakeBus
 HumaDutStqFastTypeQBWakeCsrThird HumaDutStqFastTypeQBWakeCsrPick HumaDutRobDoneGrant.
Module StqFastTypeQBWakeCsrDepart.
Import StqFastTypeQBWakeCsrPick StqFastTypeQBWakeCsrReady.
Lemma issued d st : observed d st -> pick st 1 (GprIqLayout.take O O)=1 -> waiting st=false.
Proof.
 intros H Y.
 pose proof (NpcDeepLdIqWakeEdge.issued false _ _ O O H ltac:(lia) ltac:(lia) Y) as X.
 pose proof (NpcDeepLdIqWakeEdge.issued true _ _ O O H ltac:(lia) ltac:(lia) Y) as W.
 pose proof (NpcDeepLdIqWakeReady.current _ _ O O H ltac:(lia) ltac:(lia) Y) as E.
 change (flag st 237029=false) in X. change (flag st 237030=false) in W. change (flag st 17320=true) in E.
 pose proof (RobGrant.logical_not _ _ H 17319 103 178 17283 _ ltac:(vm_compute;reflexivity) (operand3 H)) as R.
 pose proof (CsrIrq.land _ _ H 17320 117 698 17318 17319 _ _ ltac:(vm_compute;reflexivity)
   (tap_bit _ _ H 17318 114 79 ltac:(vm_compute;auto)) R) as A.
 rewrite (ReadRoute.bit_value _ _ _ _ A),andb_true_iff,negb_true_iff in E. unfold waiting. now rewrite X,W,(proj2 E).
Qed.
Definition signal st x :=flag st x && Z.testbit (word st 14319)
  (word st (if x=?237029 then 237019 else if x=?237030 then 237023 else 237025)).
Definition transition st:=exists x,237029<=x<=237031 /\ signal st x=true.
Lemma reason init env s q : DutTrace.legal init env s (S q) ->
 MatchDecodeBus.powered (env q)=true -> GprIqStage.active (fst(s q)) O=false ->
 waiting (fst(s q))=true -> waiting (fst(s(S q)))=false -> transition (fst(s q)).
Proof.
 intros L R N B G.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 pose proof (NpcDeepLdIqWakeEdge.edge false _ _ _ _ O L ltac:(lia) R) as X.
 pose proof (NpcDeepLdIqWakeEdge.edge true _ _ _ _ O L ltac:(lia) R) as Y.
 pose proof (StqFastTypeQBWakeCsrThird.edge _ _ _ _ L R) as Z.
 cbv zeta in X,Y,Z. rewrite N,(NpcDeepLdIqWakeBus.select false _ _ O H ltac:(lia)) in X.
 rewrite N,(NpcDeepLdIqWakeBus.select true _ _ O H ltac:(lia)) in Y.
 rewrite N,(StqFastTypeQBWakeCsrThird.bus _ _ H) in Z.
 unfold waiting in B,G. rewrite !orb_true_iff in B. rewrite !orb_false_iff in G.
 destruct G as [[A C] D]. destruct B as [[F|F]|F].
 - change (NpcDeepLdIqWakeEdge.waiting false (fst(s(S q))) O=false) in A.
   change (NpcDeepLdIqWakeEdge.waiting false (fst(s q)) O=true) in F.
   rewrite X,F,orb_true_l,andb_true_l,negb_false_iff in A.
   exists 237029. split;[lia|]. apply andb_true_iff. exact (conj F A).
 - change (NpcDeepLdIqWakeEdge.waiting true (fst(s(S q))) O=false) in C.
   change (NpcDeepLdIqWakeEdge.waiting true (fst(s q)) O=true) in F.
   rewrite Y,F,orb_true_l,andb_true_l,negb_false_iff in C.
   exists 237030. split;[lia|]. apply andb_true_iff. exact (conj F C).
 - change (StqFastTypeQBWakeCsrThird.waiting (fst(s(S q)))=false) in D.
   change (StqFastTypeQBWakeCsrThird.waiting (fst(s q))=true) in F.
   rewrite Z,F,andb_true_l,negb_false_iff in D.
   exists 237031. split;[lia|]. apply andb_true_iff. exact (conj F D).
Qed.
End StqFastTypeQBWakeCsrDepart.
