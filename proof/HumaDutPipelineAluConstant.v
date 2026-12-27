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
From Huma Require Import HumaDutWbRob HumaDutWbRobRetained HumaDutWbRobNonzero HumaDutWbRobCommit
 HumaDutLoadCore HumaDutReadZero.
From Huma Require Import HumaDutStqFastTypeQBHeldSelectAlu HumaDutReadZero HumaDutPipelineDelivery
 HumaDutGprIqLayout.
From Huma Require Import HumaDutGprOriginMatch.
From Huma Require Import HumaDutGprIqGrant HumaDutGprOrigin HumaDutBus.

From Huma Require Import HumaDutPipelineRegisterReference HumaDutStqDataVersion.
From Huma Require Import HumaDutWbRobOrdinary HumaDutEdge HumaDutRobDonePhysical.
From Huma Require Import HumaDutCsrPathIqOperandAlu HumaDutPipelineRegisterVersion
 HumaDutNpcDeepLdIqReads HumaDutNpcDeepLdIqNetworks HumaDutNpcDeepLdIqPrf HumaDutWbRobTransition
 HumaDutPipelineWidth HumaDutSequential HumaDutArithmetic HumaDutStqFastTypeQNoA HumaDutSlots
 HumaDutGuard.

From Huma Require Import HumaDutLdEnable HumaDutStqFastTypeQPlain HumaDutStqFastTypeQBHeldSeedOnce
 HumaDutStqFastTypeQBHeldWideTime HumaDutCsrPathIqOperandSent HumaDutCsrPathIqOperandMap
 HumaDutCsrPathIqOperandMask HumaDutCsrPathIqSrcRead HumaDutCsrPathIqOperandIssue
 HumaDutNpcDeepLdIqWakeRead HumaDutNpcDeepLdIqWakeAccount HumaDutAddMove HumaDutNpcDeepLdIqFetch.

From Huma Require Import HumaDutPipelineOperandGrant HumaDutPipelineOperandReference
 HumaDutGprPositiveLookup.
From Huma Require Import HumaDutNpcDeepLdIqFeed.
From Huma Require Import HumaDutNpcDeepLdIqLsuStable.
From Huma Require Import HumaDutPipelineAluEffect HumaDutPipelineAluReplay
 HumaDutStqFastTypeQBHeldRelay HumaDutExAlu.
From Huma Require Import HumaDutPipelineOperands.
Module PipelineAluConstant.
Import LoadLogic ReadZero WbRob WbRobRetained WbRobNonzero WbRobTransition StqFastTypeQBHeldSelectAlu PipelineRegisterReference.
Definition cancels s c (v w:nat*Z):=match c with
 | ExAlu.SUB | ExAlu.XOR => snd v=snd w /\ StqDataVersion.fetch s v=StqDataVersion.fetch s w
 | ExAlu.AND => snd v=0 \/ snd w=0
 | _ => snd v=0 /\ snd w=0 end.
Lemma constant s c v w (read:nat*Z->Z):cancels s c v w ->
 (snd v=snd w -> StqDataVersion.fetch s v=StqDataVersion.fetch s w -> read v=read w) ->
 (forall a,snd a=0 -> read a=0) -> ExAlu.result c (read v) (read w)=0.
Proof.
 unfold ExAlu.result. destruct c;cbn [cancels ExAlu.operation].
 - intros [V W] _ R. rewrite (R _ V),(R _ W). reflexivity.
 - intros [T F] H R. rewrite (H T F),Z.sub_diag. reflexivity.
 - intros [V|W] _ R;[rewrite (R _ V),Z.land_0_l|rewrite (R _ W),Z.land_0_r];reflexivity.
 - intros [V W] _ R. rewrite (R _ V),(R _ W). reflexivity.
 - intros [T F] H R. rewrite (H T F),Z.lxor_nilpotent. reflexivity.
Qed.
Definition zeros s old k i x c:=cancels s c (version old k i x false) (version old k i x true).
Theorem issued init env s k c :
 DutTrace.legal init env s (S k) ->
 let i:=Slots.slot (env(S k)) in
 Priority.event (env k) (env(S k)) (fst(s k)) i ->
 StqFastTypeQNoA.rv32im s k -> Arithmetic.normal env s k i ->
 let x:=GprOriginMatch.insn (GprOrigin.source s k i) in
 x mod 128=51 -> zeros s (fst(s k)) k i x c -> PipelineAluReplay.issued c s k i.
Proof.
 intros L i E R C x O Read t m A p P Cl u U En Y q Q G.
 set (rel:=fun a b=>ExAlu.result c a b=0).
 assert (H:PipelineOperands.grants rel s k i).
 { refine (PipelineOperands.operands _ _ _ _ _ L E R C O _).
   intros read Zero Same. unfold rel. apply (constant s _ _ _ read Read);auto. }
 destruct (H t m A p P Cl u U En Y q Q G) as [Actual Reference].
 exact (eq_trans Actual (eq_sym Reference)).
Qed.
End PipelineAluConstant.
