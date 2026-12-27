From Huma Require Import HumaDutStqFastTypeQBWakeLaunch.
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

From Huma Require Import HumaDutStqFastTypeQBPayload.
From Huma Require Import HumaDutStqFastTypeQBPayloadAge HumaDutStqDataVersion.

From Huma Require Import HumaDutStqDataVersion.
From Huma Require Import HumaDutStqFastTypeQBDProducer HumaDutStqFastTypeQBDSample.

From Huma Require Import HumaDutStqFastTypeQBHeldTime HumaDutMatchReplay HumaDutStqDataTag
 HumaDutPriority.

From Huma Require Import HumaDutFrontRetired.

From Huma Require Import HumaDutPipelineJoint HumaDutPipelinePending.
From Huma Require Import HumaDutEdge HumaDutPipelineSource HumaDutStqFastTypeQBHeldQuiet
 HumaDutStqFastTypeQBHeldOnceEdge.
From Huma Require Import HumaDutGprPermit HumaDutMatchDecodeBus.
From Huma Require Import HumaDutStqFastTypeQBHeldSeedOnce.
From Huma Require Import HumaDutStqFastTypeQBWakeCover HumaDutStqFastTypeQBWakeName HumaDutMatchReplay.
From Huma Require Import HumaDutStqFastTypeQBWakeStart.
From Huma Require Import HumaDutStqFastTypeQBWakeSeed.
From Huma Require Import HumaDutStqFastTypeQPlain.
From Huma Require Import HumaDutNpcDeepLdIqBusyWindow.
From Huma Require Import HumaDutPipelineCarrySource HumaDutStqFastTypeQBPaidResident
 HumaDutStqFastTypeQBDTag HumaDutStqFastTypeQBWakeDemand HumaDutPc HumaDutFrame
 HumaDutPipelineHeldAge HumaDutNpcDeepLdIqAgLock HumaDutNpcDeepLdIqAgPressure HumaDutStqDataForward
 HumaDutStqFastTypeQBHeldWideTime.
From Huma Require Import HumaDutWbRobNonzero HumaDutRobDonePhysical.
From Huma Require Import HumaDutPipelineCarryWake HumaDutNpcDeepLdIqAgAnswer HumaDutPipelineHeldPort.
Module PipelineSeed.
Import StqFastTypeQBPayload StqFastTypeQBPayloadAge StqDataVersion StqFastTypeQBDProducer StqFastTypeQBHeldTime.
Lemma powered init env s j i a b k p :
 DutTrace.legal init env s (S j) -> span env s j i a b ->
 last (std s j i) a j k p -> (a<k)%nat ->
 (1<k)%nat /\ DutTrace.signal (env (Nat.pred k)) reset_n_id 1 1.
Proof.
 intros L [[C _] _] [T _] K.
 assert (J:(0<a)%nat).
 { destruct a;[|lia].
   pose proof (StqFastTypeQBHeldQuiet.rst env O (proj1 (proj1 (proj2 C) O ltac:(lia)))) as V.
   change (MatchDecodeBus.powered (env O)=true) in V. rewrite (GprPermit.reset0 _ _ _ _ L) in V. discriminate. }
 split;[lia|exact (proj1 (proj1 (proj2 C) (Nat.pred k) ltac:(lia)))].
Qed.
Definition control (s:nat->IFF) k a t :=
 StqFastTypeQBHeldWideTime.pressure s k a t \/
 (StqDataForward.fast (fst(s k)) a=true -> NpcDeepLdIqAgPressure.hit_port (fst(s k)) a).
Lemma old_control s k a t:NpcDeepLdIqBusyWindow.control s k a t -> control s k a t.
Proof. intros [A|[_ B]];[left|right];assumption. Qed.
Lemma locked init env s j i a b k x :
 DutTrace.legal init env s (S j) -> Priority.event (env j) (env(S j)) (fst(s j)) i ->
 (i<8)%nat -> StqFastTypeQPlain.no_atomic s (S j) -> span env s j i a b ->
 (a<k /\ S k<j)%nat ->
 let v:=rs2 (fst(s j)) j i x in StqFastTypeQBDTag.tag s a b=snd v -> snd v<>0 ->
 0<snd v<128 /\ NpcDeepLdIqAgPressure.locked s k (snd v) (fst v).
Proof.
 intros L E I N B T v X NZ.
 pose proof (DutEdge.previous _ _ _ _ L) as K.
 pose proof (StqFastTypeQBPaidResident.location _ _ _ _ _ _ _ K (proj1 B)) as Orig.
 assert (H:0<snd v<128).
 { destruct (Frame.at_edge _ _ _ _ (StqDataTag.prefix _ _ _ _ a K ltac:(lia))) as [d F].
   destruct (StqFastTypeQBWakeDemand.pins b (proj1 (proj1 (proj2 Orig)))) as (_&_&D&_&_&P&_).
   pose proof (proj1 (PhysicalPc.get _ _ F _ _ _ _ P)) as W. rewrite D in W.
   change (0<=StqFastTypeQBDTag.tag s a b<128) in W. rewrite X in W. lia. }
 assert (W:NpcDeepLdIqAgLock.hold s k (snd v)).
 { destruct a as [|a].
   { pose proof (StqFastTypeQBHeldQuiet.rst env 0%nat (proj1 (proj1 (proj2 (proj1 Orig)) 0%nat ltac:(lia)))) as R.
     change (MatchDecodeBus.powered (env 0%nat)=true) in R. rewrite (GprPermit.reset0 _ _ _ _ L) in R. discriminate. }
   unfold v,rs2 in *. cbv zeta in *. destruct (bitSlice x 20 25=?0) eqn:Z;[contradiction NZ;reflexivity|].
   apply Z.eqb_neq in Z. pose proof (bitSlice_bounds 20 25 x) as D. change (0<=bitSlice x 20 25<32) in D.
   exact (PipelineCarrySource.hold init env s j i a b k (bitSlice x 20 25) L N E I Orig T ltac:(lia) NZ). }
 pose proof (time (fst(s j)) j i x) as T0. fold v in T0.
 split;[exact H|].
 exact (PipelineHeldAge.locked init env s j k i x true K (PipelineJoint.plain s _ j N ltac:(lia))
  (proj1 (proj2 E)) ltac:(intros u U;destruct (proj1 (proj2 (proj1 Orig)) u ltac:(lia)) as [R [G _]];exact (conj R G))
  (proj2 T) ltac:(change (k<fst v<=j)%nat;lia) H ltac:(lia) W).
Qed.
Lemma certify init env s j i a b k x :
 DutTrace.legal init env s (S j) -> Priority.event (env j) (env(S j)) (fst(s j)) i ->
 (i<8)%nat -> StqFastTypeQPlain.no_atomic s (S j) -> span env s j i a b ->
 (a<k /\ S k<j)%nat ->
 let v:=rs2 (fst(s j)) j i x in StqFastTypeQBDTag.tag s a b=snd v -> snd v<>0 ->
 control s k (snd v) (fst v) -> NpcDeepLdIqBusyWindow.control s k (snd v) (fst v).
Proof.
 intros L E I N B T v X NZ [A|A];[left;exact A|]. right;split;[|exact A].
 exact (NpcDeepLdIqBusyWindow.restrict _ _ _ _ (proj2 (locked init env s j i a b k x L E I N B T X NZ))).
Qed.
Lemma history init env s j i a b k q x :
 DutTrace.legal init env s (S j) -> Priority.event (env j) (env(S j)) (fst(s j)) i ->
 StqFastTypeQPlain.no_atomic s (S j) -> span env s j i a b ->
 (0<a /\ a<=q /\ q<k<j)%nat -> let v:=snd (rs2 (fst(s j)) j i x) in v<>0 ->
 NpcDeepLdIqBusyWindow.stripped s q v k -> NpcDeepLdIqBusyWindow.answer s q v k.
Proof.
 intros L E N B T v NZ. destruct a as [|a];[lia|].
 pose proof (StqFastTypeQBPaidResident.location _ _ _ _ _ _ _ (DutEdge.previous _ _ _ _ L) (proj1 B)) as O.
 assert (A:WbRobNonzero.allocated_lane s j (RobPhysical.index (fst(s j)) i) a b).
 { exact (conj (conj (proj1 (proj1 O)) (conj (proj1 (proj2 (proj1 B))) (proj2 (proj2 (proj1 O))))) (proj2 O)). }
 unfold v,rs2 in *. cbv zeta in *. destruct (bitSlice x 20 25=?0) eqn:Z;[contradiction NZ;reflexivity|].
 apply Z.eqb_neq in Z. pose proof (bitSlice_bounds 20 25 x) as D. change (0<=bitSlice x 20 25<32) in D.
 exact (NpcDeepLdIqBusyWindow.discharge init env s j i a b q k (bitSlice x 20 25) L E N A ltac:(lia) ltac:(lia) NZ).
Qed.
Definition evidence (s:nat->IFF) a b k (v:nat*Z) :=
 ((StqFastTypeQBHeldSeedOnce.pending s k (snd v) \/
  forall q,(a<=q<k)%nat -> StqFastTypeQBWakeStart.response s a b (snd v) q k \/
   NpcDeepLdIqBusyWindow.stripped s q (snd v) k) /\
 control s k (snd v) (fst v)) \/
 (forall q,(a<=q<k)%nat -> NpcDeepLdIqAgAnswer.stripped s q (snd v) k).

Definition inputs env s j i x :=
 let r:=bitSlice x 20 25 in let v:=rs2 (fst(s j)) j i x in
 r<>0 -> StqFastTypeQPlain.no_atomic s (S j) /\
 forall a b,span env s j i a b ->
 forall k p,last (std s j i) a j k p -> snd v<>0 ->
 evidence s a b k v.
Lemma certified init env s j i x a b k p :
 DutTrace.legal init env s (S j) -> Priority.event (env j) (env(S j)) (fst(s j)) i ->
 (i<8)%nat -> MatchReplay.dispatched s j i=x -> StqFastTypeQPlain.no_atomic s (S j) ->
 span env s j i a b -> last (std s j i) a j k p ->
 let v:=rs2 (fst(s j)) j i x in snd v<>0 -> evidence s a b k v ->
 once s k (snd v) (fst v) /\ StqFastTypeQBHeldWideTime.pressure s k (snd v) (fst v).
Proof.
 intros L E I DX N B V v0 R W. unfold v0 in *. clear v0.
 pose proof (DutEdge.previous _ _ _ _ L) as Lj.
 pose proof (PipelineJoint.plain s _ j N ltac:(lia)) as Nj.
 destruct (StqFastTypeQBWakeLaunch.dispatched init env s j i a b k p Lj Nj
   (FrontRetired.pending _ _ _ _ Lj Nj) B V) as [A Launch].
 destruct (powered _ _ _ _ _ _ _ _ _ L B V A) as [P S0].
 pose proof (proj1 V) as T. pose proof (time (fst(s j)) j i x) as J.
 destruct (StqFastTypeQBDSample.replay _ _ _ _ _ _ _ Lj B) as (r&h&_&U&_).
 pose proof (proj1 U) as H.
 pose proof (StqDataTag.prefix _ _ _ _ _ Lj (proj2 J)) as Lt.
 set (v:=rs2 (fst(s j)) j i x) in *.
 pose proof (proj2 (PipelinePending.combined _ _ _ _ Lt
    (PipelineJoint.plain _ _ _ N (Nat.le_trans _ j _ (proj2 J) (Nat.le_succ_diag_r j))))) as C.
 assert (Ready:ready env s a (fst v)).
 { intros t F. destruct (proj1 (proj2 (proj1 (proj1 B))) t ltac:(lia)) as [X [G _]]. exact (conj X G). }
 pose proof (StqFastTypeQBWakeName.name _ _ _ _ _ _ _ _ Lj E I Nj B DX) as X0.
 pose proof (StqFastTypeQBHeldQuiet.quiet init env s j i a b (S a) x L E I N B ltac:(lia)) as Z.
 change (StqFastTypeQBHeldOnceEdge.quiet s (S a) (fst v) (snd v)) in Z.
 assert (Both:(StqFastTypeQBHeldSeedOnce.pending s k (snd v) \/
  forall q,(a<=q<k)%nat -> StqFastTypeQBWakeStart.response s a b (snd v) q k \/
   NpcDeepLdIqBusyWindow.stripped s q (snd v) k) /\
 control s k (snd v) (fst v)).
 { destruct W as [W|W];[exact W|].
   split;[right;intros q Q;right;right;exact (W q Q)|left].
   destruct (locked init env s j i a b k x L E I N B ltac:(lia) X0 R) as [Range Lock].
   destruct (PipelineCarryWake.event init env s j i a b k x L E I N B ltac:(lia) Launch X0 Range) as (q&Q&Y).
   refine (NpcDeepLdIqAgLock.masked init env s (fst v) k (snd v) Lt (proj1 C) ltac:(lia) R
     ltac:(intros u F;apply Ready;lia) Lock _).
   intros l U0. exact (PipelineHeldPort.excludes init env s (fst v) a k (snd v) q l Lt C ltac:(lia)
     Range Ready Z Lock Y (PipelineCarryWake.requested init env s j i a b k q x L E I N B ltac:(lia) R (W q Q)) U0). }
 destruct Both as [M Qctl].
 pose proof (certify init env s j i a b k x L E I N B ltac:(lia) X0 R Qctl) as Qfull.
 pose proof (NpcDeepLdIqBusyWindow.checked init env s (fst v) k (fst v) (snd v)
   Lt (proj1 C) ltac:(lia) R ltac:(intros u F;apply Ready;lia) Qfull) as Q.
 split;[|exact Q]. 
 destruct M as [M|M].
 - exact (StqFastTypeQBHeldSeedOnce.reduce init env s k (snd v) (fst v) Lt C ltac:(lia) R S0
    ltac:(intros u F;apply Ready;lia) Q ltac:(intros u F;apply Z;lia) M).
 - assert (W0:forall q,(a<=q<k)%nat -> StqFastTypeQBWakeStart.response s a b (snd v) q k).
   { intros q V0. destruct (M q V0) as [Y|Y];[exact Y|].
     exact (StqFastTypeQBWakeSeed.port init env s (fst v) a b q k (snd v) Lt C ltac:(lia)
       (proj1 (proj1 (proj2 (proj2 (proj1 B))))) X0 R Ready (history init env s j i a b k q x L E N B ltac:(lia) R Y)). }
   exact (StqFastTypeQBWakeCover.reduce init env s a b k (snd v) (fst v) Lt C ltac:(lia) R Ready Z Q
    (StqFastTypeQBWakeCover.event _ _ _ _ _ X0 Launch A
     (fun q Q0=>StqFastTypeQBWakeStart.recover init env s j i x a b k p q L E I DX N B V Q0 (W0 q Q0)))).
Qed.
Theorem reduce init env s j i x :
 DutTrace.legal init env s (S j) -> Priority.event (env j) (env(S j)) (fst(s j)) i ->
 (i<8)%nat -> MatchReplay.dispatched s j i=x -> inputs env s j i x -> PipelineSource.inputs env s j i x.
Proof.
 intros L E I DX D NZ a b B k p V R.
 destruct (D NZ) as [N W]. specialize (W a b B k p V R).
 destruct (certified init env s j i x a b k p L E I DX N B V R W) as [O Q].
 split;[do 7 right;exact O|exact Q].
Qed.
End PipelineSeed.
