From Coq Require Import List ZArith Bool Lia PrimString Permutation.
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
Local Opaque inputs cells outputs declsVModuleDecl.

From Huma Require Import HumaDutPriority HumaDutSlots.
From Huma Require Import HumaDutArithmetic.
From Huma Require Import HumaDutGprPositiveLookup.
From Huma Require Import HumaDutBus.

From Huma Require Import HumaDutGprOrigin HumaDutGprOriginMatch HumaDutStqFastTypeQNoA.
From Huma Require Import HumaDutPipelineWidth.
From Huma Require Import HumaDutMoveRoute.

From Huma Require Import HumaDutNpcNextIndirect.
From Huma Require Import HumaDutExAlu.

From Huma Require Import HumaDutPipelineImmediateTrace HumaDutPipelineArithmetic.
From Huma Require Import HumaDutPipelineImmediateWake HumaDutPipelineImmediateReplay
 HumaDutPipelineOperandGrant.
From Huma Require Import HumaDutLogicProducer HumaDutCompareImm HumaDutPipelineImmediateEval
 HumaDutPipelineImmediateOp HumaDutArbBus HumaDutShiftProducer HumaDutShiftRef.
Module PipelineImmediateLogic.
Definition kind f := f=2 \/ f=3 \/ f=4 \/ f=6 \/ f=7.
Definition encoding x := x mod 128=19 /\ (kind (bitSlice x 12 15) \/ exists c,bitSlice x 12 15=ShiftRef.code c /\ bitSlice x 25 32=ShiftRef.top c).
Definition request s j i x := encoding x /\
 (bitSlice x 7 12<>0 -> PipelineImmediateWake.inputs s j i x).
Lemma legal x: encoding x -> GprPositiveLookup.encoding x.
Proof.
 intros [O F]. unfold GprPositiveLookup.encoding,GprPositiveLookup.legal. right;right;right.
 split;[exact O|]. destruct F as [F|[c [F G]]];[left;unfold kind in F;lia|].
 destruct c;cbn [ShiftRef.top ShiftRef.code] in F,G;lia.
Qed.
Lemma shift s j i x c : PipelineImmediateReplay.data (PipelineImmediateEval.Shift c) s j i false
  (Bus.word (fst(s(S j))) 215200) (NpcNextIndirect.immediate x) -> ShiftProducer.data s j i x true c.
Proof.
 unfold ShiftProducer.data,ShiftProducer.count. cbv zeta. rewrite <- (ShiftProducer.low x). exact (fun D=>D).
Qed.
Section Step.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Let i:=Slots.slot (env (S j)).
Let old:=fst (s j).
Let st:=fst (s (S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis E:Priority.event (env j) (env (S j)) old i.

Theorem readback_clear :
 PipelineArithmetic.decoded env s j -> request s j i x -> Arithmetic.value_ok env s j i.
Proof.
 intros C [[Op Fn] D].
 pose proof (PipelineArithmetic.normal_clear _ _ _ _ L N E C) as K.
 pose proof (proj2 (PipelineWidth.instruction _ _ _ _ L N E)) as W. fold i x in W.
 intro NZ. fold i in NZ. rewrite <-W in NZ.
 assert (No:MoveRoute.marker s j i<>1).
 { intro M. pose proof (proj2 (proj2 (MoveRoute.shape _ _ _ _ L E K ltac:(fold i;now rewrite <-W) M))) as F.
   fold i in F. rewrite <- W in F. destruct Fn as [Fn|[c [Fn _]]];[unfold kind in Fn;lia|destruct c;cbn [ShiftRef.code] in Fn;lia]. }
 pose proof (PipelineArithmetic.allocated_clear _ _ _ _ L N E C ltac:(fold i;rewrite <- W;exact NZ) (fun _=>No)) as Tag.
 pose proof (PipelineImmediateWake.read _ _ _ _ _ L E N (proj1 K) Op (D NZ)) as Read.
 assert (Issued:PipelineImmediateReplay.issued s j i x (Bus.word st 215200)).
 { intros t m A p P Cl u U En Y q Q G.
   pose proof (proj1 Q) as J.
   pose proof (proj1 (PipelineOperandGrant.issued _ _ _ _ t m q u L E N K A ltac:(lia) U G
      (or_introl Op) (fun _=>Read t m A p P Cl u U En Y q Q G))) as Val.
   fold i x in Val. unfold PipelineImmediateTrace.pc. rewrite Op in Val |- *. exact Val. }
 assert (V:forall m,PipelineImmediateEval.immediate m=true -> bitSlice x 12 15=PipelineImmediateEval.func m -> PipelineImmediateEval.top m (bitSlice x 25 32) ->
   PipelineImmediateReplay.data m s j i false (Bus.word st 215200) (NpcNextIndirect.immediate x)).
 { intros m Mode F Top.
   assert (Match:PipelineImmediateOp.matches m x) by (unfold PipelineImmediateOp.matches,PipelineImmediateTrace.fn;rewrite Op;exact F).
   pose proof (PipelineImmediateReplay.execute _ _ _ _ _ _ m L E N (proj1 K) (or_introl Op) Mode Match Top (fun _=>No) NZ Tag Issued) as B.
   fold i x in B. unfold PipelineImmediateTrace.pc,PipelineImmediateTrace.imm in B. rewrite Op in B.
   assert (I:0<=NpcNextIndirect.immediate x<2^32) by exact (ArbBus.range _ _ 20 12 ltac:(lia) ltac:(lia)).
   change (PipelineImmediateReplay.data m s j i false (Bus.word st 215200) (NpcNextIndirect.immediate x mod 2^32)) in B.
   rewrite (Z.mod_small _ _ I) in B. exact B. }
 rewrite W in Op,Fn,V,NZ.
 destruct Fn as [[F|[F|[F|[F|F]]]]|[c [F G]]].
 6:{ exact (ShiftProducer.value _ _ _ _ true c L E K (conj Op (conj F G))
     (shift _ _ _ _ _ (V (PipelineImmediateEval.Shift c) eq_refl F G)) NZ). }
 - exact (CompareImm.value _ _ _ _ true L E K (conj Op F) (V PipelineImmediateEval.Signed eq_refl F I) NZ).
 - exact (CompareImm.value _ _ _ _ false L E K (conj Op F) (V PipelineImmediateEval.Unsigned eq_refl F I) NZ).
 - exact (LogicProducer.value _ _ _ _ ExAlu.XOR L E K (conj Op (conj F eq_refl)) (conj eq_refl (V PipelineImmediateEval.Xor eq_refl F I)) NZ).
 - exact (LogicProducer.value _ _ _ _ ExAlu.OR L E K (conj Op (conj F eq_refl)) (conj eq_refl (V PipelineImmediateEval.Disj eq_refl F I)) NZ).
 - exact (LogicProducer.value _ _ _ _ ExAlu.AND L E K (conj Op (conj F eq_refl)) (conj eq_refl (V PipelineImmediateEval.Conj eq_refl F I)) NZ).
Qed.
Theorem readback :
 PipelineArithmetic.regular env s j -> request s j i x -> Arithmetic.value_ok env s j i.
Proof. intro C. exact (readback_clear (PipelineArithmetic.decode _ _ _ _ L N E C)). Qed.
End Step.
End PipelineImmediateLogic.
