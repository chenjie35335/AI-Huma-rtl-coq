From Coq Require Import List ZArith Bool Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From Huma Require Import HumaDutBus HumaDutPriority HumaDutEdge HumaDutGprOrigin
 HumaDutStqFastTypeQNoA HumaDutRobDonePhysical.
From coqutil.Z Require Import BitOps.
Import Bus.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
From Huma Require Import HumaDutWbRobRetained HumaDutWbRobNonzero HumaDutWbRobCommit HumaDutLoadCore
 HumaDutReadZero.
From Huma Require Import HumaDutReadZero HumaDutPipelineDelivery HumaDutGprIqLayout.
From Huma Require Import HumaDutGprOriginMatch.
From Huma Require Import HumaDutGprIqGrant HumaDutGprOrigin HumaDutBus.

From Huma Require Import HumaDutPipelineRegisterReference HumaDutStqDataVersion.
From Huma Require Import HumaDutWbRobOrdinary HumaDutEdge HumaDutRobDonePhysical.
From Huma Require Import HumaDutCsrPathIqOperandAlu HumaDutPipelineRegisterVersion
 HumaDutNpcDeepLdIqPrf HumaDutStqFastTypeQNoA HumaDutGuard.

From Huma Require Import HumaDutLdEnable HumaDutStqFastTypeQPlain HumaDutStqFastTypeQBHeldWideTime
 HumaDutCsrPathIqOperandSent HumaDutCsrPathIqOperandMap HumaDutCsrPathIqOperandMask
 HumaDutCsrPathIqSrcRead HumaDutCsrPathIqOperandIssue HumaDutAddMove.

From Huma Require Import HumaDutPipelineOperandGrant.

From Huma Require Import HumaDutPipelineHeldWake HumaDutPipelineHeldAge HumaDutNpcDeepLdIqAgLock
 HumaDutNpcDeepLdIqAgAnswer HumaDutStqFastTypeQBHeldTime HumaDutPipelineJoint
 HumaDutCsrPathIqOperandImmediate HumaDutCsrPathIqOperandImmSent HumaDutCsrPathIqOperandImmOp
 HumaDutStqFastTypeQBDVersion.
From Huma Require Import HumaDutPipelineCarryHistory HumaDutPipelineCarrySource HumaDutPipelineWakeSurvive HumaDutNpcDeepLdIqVersion.
From Huma Require Import HumaDutPipelineBusyDual HumaDutNpcDeepStaTlbBusyEffective
 HumaDutNpcDeepLdIqWakeLaunch HumaDutNpcDeepLdIqWakeRules HumaDutMatchExtract
 HumaDutNpcDeepLdIqWakeHistory HumaDutNpcDeepLdIqNetworks HumaDutPipelineStoreBoth
 HumaDutPipelineStoreWindow HumaDutPipelineWakeFind HumaDutPipelineIqRead.
From Huma Require Import HumaDutPipelineDualRead HumaDutPipelineLoadConsensus
 HumaDutPipelineImmediateReplay HumaDutPipelineImmediateTrace HumaDutPipelineImmediateWindow
 HumaDutArithmetic HumaDutSlots HumaDutStqFastTypeQBHeldRelay.
Module PipelineDualIssue.
Import LoadLogic ReadZero WbRobRetained WbRobNonzero PipelineRegisterReference.
(* Restrict the collision check to an actually routed, enabled operand with
   a nonzero physical tag and a memory wake owned by that generation. *)
Definition unambiguous s k i :=
 let x:=GprOriginMatch.insn (GprOrigin.source s k i) in
 forall t m,allocated_lane s k (RobPhysical.index (fst(s k)) i) t m ->
 forall u q,(u<6 /\ S q<k)%nat -> GprIqGrant.route s t m q (GprIqLayout.arg u) ->
 forall b,(x mod 128=51 \/ x mod 128=19 /\ b=false) ->
 let v:=version (fst(s k)) k i x b in 0<snd v<128 ->
 forall p n z,(p<q /\ z<18)%nat -> PipelineWakeFind.pulse s t (snd v) p n z ->
 (17<=PipelineWakeFind.stamp p z)%nat ->
 PipelineLoadConsensus.agrees (fst(s(PipelineWakeFind.stamp p z))) n.
Definition safe s k i:= PipelineStoreWindow.quiet s k \/ unambiguous s k i.
Definition consistent s k i :=
 let x:=GprOriginMatch.insn (GprOrigin.source s k i) in
 forall t m,allocated_lane s k (RobPhysical.index (fst(s k)) i) t m ->
 forall u q,(u<6 /\ S q<k)%nat -> GprIqGrant.route s t m q (GprIqLayout.arg u) ->
 forall b,(x mod 128=51 \/ x mod 128=19 /\ b=false) ->
 let v:=version (fst(s k)) k i x b in 0<snd v<128 ->
 NpcDeepLdIqNetworks.read (fst(s q)) (snd v)<>StqDataVersion.fetch s v ->
 forall p n z,(p<q /\ z<18)%nat -> PipelineWakeFind.pulse s t (snd v) p n z ->
 (17<=PipelineWakeFind.stamp p z)%nat ->
 PipelineLoadConsensus.agrees (fst(s(PipelineWakeFind.stamp p z))) n.
Definition usable s k i:=safe s k i \/ consistent s k i.
Section Step.
Variables (init:State) (env:nat->State) (s:nat->IFF) (k:nat).
Let i:=Slots.slot (env (S k)).
Let x:=GprOriginMatch.insn (GprOrigin.source s k i).
Hypothesis L:DutTrace.legal init env s (S k).
Hypothesis E:Priority.event (env k) (env (S k)) (fst(s k)) i.
Hypothesis N:StqFastTypeQNoA.rv32im s (S k).
Hypothesis C:Arithmetic.normal env s k i.
Hypothesis W:usable s k i.
Let R:StqFastTypeQNoA.rv32im s k:=fun t m T=>N t m (Nat.lt_trans _ _ _ T (Nat.lt_succ_diag_r k)).
Lemma live t m u q b :
 (x mod 128=51 \/ x mod 128=19 /\ b=false) ->
 allocated_lane s k (RobPhysical.index (fst(s k)) i) t m ->
 (u<6 /\ S q<k)%nat -> GprIqGrant.route s t m q (GprIqLayout.arg u) ->
 let v:=version (fst(s k)) k i x b in 0<snd v<128 ->
 NpcDeepLdIqNetworks.read (fst(s q)) (snd v)=StqDataVersion.fetch s v.
Proof.
 intros O A U G v V. destruct (Z.eq_dec (NpcDeepLdIqNetworks.read (fst(s q)) (snd v)) (StqDataVersion.fetch s v)) as [Eq|Diff];[exact Eq|].
 destruct W as [[B|B]|B].
 - exact (PipelineDualRead.effective _ _ _ _ _ t m u q b L E N (proj1 C) O A U G B V).
 - refine (PipelineDualRead.read _ _ _ _ _ t m u q b L E R (proj1 C) O
    (StqFastTypeQNoA.plain _ _ _ _ L N) A U G V _).
   intros p n z P Y. apply (PipelineStoreBoth.resolve _ _ _ _ L N).
   + unfold PipelineWakeFind.stamp. destruct (z<?4)%nat;lia.
   + intros J. right. exact (B t m A u q U G b O V p n z P Y J).
 - refine (PipelineDualRead.read _ _ _ _ _ t m u q b L E R (proj1 C) O
    (StqFastTypeQNoA.plain _ _ _ _ L N) A U G V _).
   intros p n z P Y. apply (PipelineStoreBoth.resolve _ _ _ _ L N).
   + unfold PipelineWakeFind.stamp. destruct (z<?4)%nat;lia.
   + intros J. right. exact (B t m A u q U G b O V Diff p n z P Y J).
Qed.
Theorem registers (prior:(nat->IFF)->nat->nat->nat->nat->Prop) (age:forall s p n u q,prior s p n u q -> (0<q<p)%nat) :
 x mod 128=51 -> PipelineIqRead.received prior s k i.
Proof.
 intro O. refine (PipelineIqRead.issued prior age _ _ _ _ L E R C O _).
 intros t m A p P Cl u U En Y q Q G b v V.
 pose proof (age _ _ _ _ _ Q) as J.
 exact (live t m u q b (or_introl O) A ltac:(lia) G V).
Qed.
Theorem immediate : x mod 128=19 -> PipelineImmediateReplay.issued s k i x (word (fst(s(S k))) 215200).
Proof.
 intros O t m A p P Cl u U En Y q Q G.
 pose proof (proj1 Q) as J.
 assert (B:PipelineOperandGrant.available s k i q x).
 { intro V. exact (live t m u q false (or_intror (conj O eq_refl)) A ltac:(lia) G V). }
 pose proof (proj1 (PipelineOperandGrant.issued _ _ _ _ t m q u L E R C A ltac:(lia) U G
     (or_introl O) (fun _=>B))) as Val.
 fold i x in Val. unfold PipelineImmediateTrace.pc. rewrite O in Val |- *. exact Val.
Qed.
End Step.
End PipelineDualIssue.
