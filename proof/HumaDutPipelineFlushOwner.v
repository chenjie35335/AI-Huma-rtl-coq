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
From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutWbRobRetained.
Import WbRobRetained.
From Huma Require Import HumaDutWbRobEnqueue HumaDutStqWrite.

From Huma Require Import HumaDutNpcDeepLdWindow HumaDutStqFastTypeQPlain.
Import NpcDeepLdWindow.
From Huma Require Import HumaDutNpcDeepLdIqUnique.

Import StqWrite.

From Huma Require Import HumaDutGprIqRequest HumaDutWbRobNonzero HumaDutNpcDeepLdBrLive
 HumaDutFrontRetired HumaDutNpcDeepTagUnited.

From Huma Require Import HumaDutWbRobOwner.
Import WbRobRetained NpcDeepLdWindow.

From Huma Require Import HumaDutNpcDeepLdIqActiveAge HumaDutNpcDeepLdIqClash HumaDutNpcDeepLdIqSc
 HumaDutNpcDeepPartSource HumaDutWbRobEnqueue HumaDutNpcDeepLdBound.

From Huma Require Import HumaDutNpcDeepLdMask HumaDutLdOwnerLive HumaDutLdOwnerRead HumaDutSqNextMonitors
 HumaDutExLoadQueue HumaDutNpcDeepLdIqBlock HumaDutNpcDeepLdIqRelease HumaDutNpcDeepLdIqReturn HumaDutPipelineCoverage
 HumaDutPipelineJoint HumaDutNpcDeepLdAg.
From Huma Require Import HumaDutLdOwnerOrigin.
From Huma Require Import HumaDutNpcDeepLdIqMemory HumaDutNpcDeepLdSeed HumaDutNpcNextLife
 HumaDutLdOwnerJoined HumaDutSqNextOwnership HumaDutLdOwnerUnique HumaDutSqNextDispatch
 HumaDutSqNextUpdate HumaDutSqNextGeneration HumaDutSqNextSignals HumaDutSqNextReplay
 HumaDutRobFlags HumaDutRobDonePhysical HumaDutPriority HumaDutStqFastTypeLink
 HumaDutPipelineTrapDecoder HumaDutStqFastTypeQNoA HumaDutRetire HumaDutBus HumaDutSqNextEntries.
Module PipelineFlushOwner.
Import SqNextSignals SqNextGeneration SqNextOwnership.
Lemma load init env s j n :
 DutTrace.legal init env s (S j) -> (0<j)%nat -> (n<128)%nat ->
 StqFastTypeQPlain.no_atomic s j -> NpcDeepLdIqMemory.read_ld (fst(s j)) n ->
 let u:=owner (fst(s j)) (n mod 8) (n/8) in u=5 \/ u=18.
Proof.
 intros L T N B (r&q&I&X&G&Q&E) u.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [e Z].
 assert (O:NpcDeepLdIqUnique.isolated s j).
 { apply (NpcDeepLdIqActiveAge.reduce _ _ _ _ P B).
   apply NpcDeepLdIqRelease.reduce.
   exact (proj2 (NpcDeepLdIqReturn.maintained _ _ _ _ P B
     (PipelineJoint.sufficient _ _ _ _ P B (proj1 (PipelineCoverage.combined _ _ _ _ P B))))). }
 pose proof (NpcDeepLdIqActiveAge.maintained _ _ _ _ _ P B O Q) as W.
 pose proof (proj1 (andb_prop _ _ (NpcDeepLdIqMemory.sent _ _ _ _ Z I X G))) as M.
 destruct (NpcDeepLdBrLive.previous_generation _ _ _ _ q j n L ltac:(lia) Q W M E) as (k&V&_&U).
 assert (A:(n mod 8<8)%nat) by (apply Nat.mod_upper_bound;lia).
 assert (D:(n/8<16)%nat) by (apply Nat.div_lt_upper_bound;lia).
 assert (Id:(8*(n/8)+n mod 8=n)%nat) by (symmetry;apply Nat.div_mod;lia).
 rewrite <-Id in E at 1.
 destruct (LdOwnerUnique.coallocated _ _ _ _ _ _ _ _ P Q A D (recent _ _ _ _ V) E) as [F Y].
 pose proof (prefix _ _ _ _ (S k) P (proj1 V)) as Z0.
 assert (J:retained s (n mod 8) (n/8) (S k) j).
 { intros a H. unfold keep. rewrite (NpcNextLife.fire _ _ N),(U a ltac:(lia)).
   rewrite andb_true_r. exact (NpcDeepLdSeed.reset _ _ _ _ _ (prefix _ _ _ _ (S a) P (proj2 H)) Q
       (proj1 (proj2 (proj2 (proj2 V)) a H))). }
 unfold u. rewrite (LdOwnerJoined.preserve_kind _ _ _ _ _ _ _ P (proj1 V) A D J).
 unfold owner.
 rewrite (proj1 (SqNextDispatch.allocated _ _ _ _ _ _ Z0 A D (NpcDeepLdSeed.reset _ _ _ _ _ Z0 Q (proj1 (proj2 V))) F)).
 destruct Y as [-> | ->];[left|right];reflexivity.
Qed.
Theorem event init env s j i :
 DutTrace.legal init env s (S j) -> Priority.event (env j) (env(S j)) (fst(s j)) i ->
 StqFastTypeQNoA.rv32im s j -> (i<8)%nat ->
 RobFlags.on (fst(s j)) i 5=true -> RobFlags.kind (fst(s j)) i=5 \/ RobFlags.kind (fst(s j)) i=18.
Proof.
 intros L E N I Fl.
 destruct j as [|j].
 { destruct E as [_ [R _]]. destruct L as (m & ins & outs & rows & _ & _ & _ & _ & _ & F & _).
   discriminate (Retire.unique _ _ _ _ _ R F). }
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 set (st:=fst(s(S j))). set (n:=RobPhysical.index st i).
 destruct (RobPhysical.event _ _ _ _ _ L E) as [_ [_ [_ A]]].
 assert (H:(n<128)%nat) by exact (proj1 (A i ltac:(lia))).
 assert (B:(n mod 8<8)%nat) by (apply Nat.mod_upper_bound;lia).
 assert (D:(n/8<16)%nat) by (apply Nat.div_lt_upper_bound;lia).
 assert (K:RobFlags.kind st i=owner st (n mod 8) (n/8)).
 { pose proof (proj1 (SqNextReplay.event _ _ _ _ _ L E)) as X.
   change (RobFlags.kind st i=fst (SqNextReplay.replay s (S j) (n mod 8) (n/8))) in X.
   rewrite (SqNextReplay.history _ _ _ _ _ _ P B D) in X.
   unfold owner. change (RobFlags.kind st i=Bus.word st (SqNextEntries.start (n mod 8) (n/8)+15)) in X.
   rewrite <-X. unfold st. rewrite (PipelineTrapDecoder.kind _ _ _ _ _ P I).
   symmetry. apply StqFastTypeLink.bounded. }
 fold st. destruct (Z.eq_dec (RobFlags.kind st i) 5) as [Y|Y];[now left|].
 destruct (Z.eq_dec (RobFlags.kind st i) 18) as [Z|Z];[now right|].
 exfalso. assert (Clean:protected s (S j) i).
 { intros a U V r R C J.
   change (retained s (n mod 8) (n/8) a (S j)) in V.
   assert (Pa:=prefix _ _ _ _ a P ltac:(lia)).
   assert (T:(0<a)%nat).
   { destruct a;[|lia]. specialize (V O ltac:(lia)). unfold keep in V. rewrite (reset0 _ _ _ Pa) in V. discriminate. }
   destruct (LdOwnerLive.read_port _ _ _ _ _ Pa R) as (q&Route&Q&Tag&_).
   unfold violator in C. rewrite !andb_true_iff in C. destruct C as [[[_ G] _] _].
   change (rob_tag (fst(s a)) r=Z.of_nat (8*(n/8)+n mod 8)) in J.
   rewrite <-Nat.div_mod in J by lia.
   assert (Na:StqFastTypeQPlain.no_atomic s a).
   { apply (StqFastTypeQNoA.plain _ _ _ _ Pa). intros t m Ht. apply N. lia. }
   pose proof (load _ _ _ _ n (prefix _ _ _ _ (S a) P U) T H Na
     (ex_intro _ r (ex_intro _ q (conj R (conj Route (conj G (conj Q (eq_trans (eq_sym Tag) J)))))))) as M.
   unfold st in K at 2. rewrite (LdOwnerJoined.preserve_kind _ _ _ a _ _ _ P ltac:(lia) B D V) in K.
   destruct M as [M|M];congruence. }
 rewrite (proj2 (SqNextGeneration.event _ _ _ _ _ L E) Clean) in Fl. discriminate.
Qed.
End PipelineFlushOwner.
