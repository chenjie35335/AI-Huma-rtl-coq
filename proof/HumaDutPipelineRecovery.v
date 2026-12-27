From Coq Require Import List ZArith Bool Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaDutFrame HumaDutWbRobRetained HumaDutFrontRetired
 HumaDutStqFastTypeQPlain HumaDutStqFastTypeQBHeldCover.
From coqutil.Z Require Import BitOps.
Import Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
From Huma Require Import HumaDutPipelineHold HumaDutPipelineSerial HumaDutNpcDeepLdIqDivGuard
 HumaDutNpcDeepLdIqTicket HumaDutNpcDeepLdIqEarlier HumaDutCsrNormalSlotGate
 HumaDutStqFastTypeQBHeldMaskAlu HumaDutStqFastTypeQBHeldMaskMul.
Module PipelineRecovery.
Import WbRobRetained StqFastTypeQBHeldCover.
Theorem ticket init env s t :
 DutTrace.legal init env s t -> StqFastTypeQPlain.no_atomic s t ->
 launched NpcDeepLdIqTicket.circuit s t /\ recovery NpcDeepLdIqTicket.circuit s t.
Proof.
 intros L B. split.
 - intros j n u J N U E X A. exact (NpcDeepLdIqEarlier.origin init env s j n u
      (prefix _ _ _ _ j L (proj2 J)) (proj1 J) N U E X A).
 - intros j n u k J N U E X C T F Z. pose proof (prefix _ _ _ _ j L (proj2 J)) as Lj.
   destruct C as [[_ P]|[[S0 R]|[-> [V [Load K]]]]].
   + assert (B0:StqFastTypeQPlain.no_atomic s j) by (intros a i H;apply B;lia).
     intros q Q Un _ _. split;[exact (PipelineHold.interval _ _ _ _ _ _ _ Lj U P q Q)|].
     exact (StqFastTypeQBHeldMaskAlu.survives init env s j n u k q Lj N U P F B0
       (FrontRetired.pending _ _ _ _ Lj B0) Q Un).
   + assert (B0:StqFastTypeQPlain.no_atomic s j) by (intros a i H;apply B;lia).
     assert (V:u=O \/ u=2%nat \/ u=1%nat \/ u=3%nat).
     { destruct u as [|[|[|[|u]]]];try lia;contradiction. }
     assert (Cases:(u=O \/ u=2%nat) \/ (u=1%nat \/ u=3%nat)) by tauto.
     destruct Cases as [Mul|Div].
     2: exact (NpcDeepLdIqDivGuard.safe init env s j n u k Lj N Div R T F B0
        (FrontRetired.pending _ _ _ _ Lj B0)).
     exact (StqFastTypeQBHeldMaskMul.guard init env s j n u k Lj N Mul T F B0
        (FrontRetired.pending _ _ _ _ Lj B0) R).
   + destruct (Frame.at_edge _ _ _ _ Lj) as [d H].
     exact (PipelineSerial.guard _ _ _ _ _ _ Lj (CsrNormalSlotGate.live _ _ H (proj1 V)) Load K T).
Qed.
Theorem path init env s t :
 DutTrace.legal init env s t -> StqFastTypeQPlain.no_atomic s t ->
 exists c, launched c s t /\ recovery c s t.
Proof. intros L B. exists NpcDeepLdIqTicket.circuit. exact (ticket _ _ _ _ L B). Qed.
End PipelineRecovery.
