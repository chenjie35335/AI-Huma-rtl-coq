From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutBus.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutExAlu HumaDutExAluLogic.
From Huma Require Import HumaDutPipelineImmediateEval.
From Huma Require Import HumaDutShiftTree HumaDutShiftRef HumaDutShiftExecution HumaDutStatusBits HumaDutExCompare HumaDutExImmediate HumaDutExLogicImmediate
 HumaDutLogicExecution HumaDutCompareExecution HumaDutUpperExecution HumaDutPipelineImmediateTrace.
Module PipelineImmediateOp.
Import PipelineImmediateEval ExAluLogic.
Definition choose (m:mode) (A:Prop) (L:ExAlu.kind->Prop) (C:bool->Prop) (S:ShiftRef.kind->Prop) :=
 match m with
 | Plus=>A | Conj=>L ExAlu.AND | Disj=>L ExAlu.OR | Xor=>L ExAlu.XOR
 | Signed=>C true | Unsigned=>C false|RegCmp c=>C c|Shift c|RegShift c=>S c end.
Definition execution m st use_pc x y z :=
 choose m (UpperExecution.execution st use_pc x y z)
   (fun c=>LogicExecution.execution st c x y z) (fun c=>CompareExecution.execution st c x y z)
   (fun c=>ShiftExecution.execution st c x (StatusBits.field y 0 5) z).
Definition matches m x:=PipelineImmediateTrace.fn x=func m.
Lemma pc m x:matches m x -> m<>Plus -> PipelineImmediateTrace.pc x=false.
Proof.
 unfold matches,PipelineImmediateTrace.fn,PipelineImmediateTrace.pc.
 intros K Y. destruct (x mod 128=?51) eqn:D;[apply Z.eqb_eq in D;rewrite D;reflexivity|]. destruct (x mod 128=?19) eqn:E.
 - apply Z.eqb_eq in E. rewrite E. reflexivity.
 - destruct m;try destruct c;try discriminate;contradiction.
Qed.
Lemma invoke m st u a (b:bool) x y z:
 (m<>Plus -> b=false) ->
 flag st (id a)=adder m -> word st (id (ctrl u))=ctrlword m ->
 flag st (id (sel (pb u)))=immediate m -> (if immediate m then word st (id (imm (pb u))) else val st (pb u))=y ->
 flag st (id (sel (pa u)))=b ->
 (if b then word st (id (imm (pa u))) else val st (pa u))=x ->
 (ExImmediate.issued st u a b x y -> UpperExecution.execution st b x y z) ->
 (forall c,ExLogicImmediate.issued st u a c x y -> LogicExecution.execution st c x y z) ->
 (forall c,ExCompare.issued st u a c x y -> CompareExecution.execution st c x y z) ->
 (forall c,ShiftTree.issued st u a c x (StatusBits.field y 0 5) -> ShiftExecution.execution st c x (StatusBits.field y 0 5) z) ->
 execution m st b x y z.
Proof.
 intros B A D Y T P X U L C S.
 destruct m;[exact (U (conj A (conj D (conj Y (conj T (conj P X))))))| | | | | | | |].
 all: specialize (B ltac:(discriminate));subst b.
 - exact (L ExAlu.AND (conj A (conj D (conj Y (conj T (conj P X)))))).
 - exact (L ExAlu.OR (conj A (conj D (conj Y (conj T (conj P X)))))).
 - exact (L ExAlu.XOR (conj A (conj D (conj Y (conj T (conj P X)))))).
 - apply (C true). refine (conj A (conj D (conj P (conj X _)))). unfold ExImmediate.operand. now rewrite Y.
 - apply (C false). refine (conj A (conj D (conj P (conj X _)))). unfold ExImmediate.operand. now rewrite Y.
 - apply (S c). refine (conj A (conj D (conj P (conj X _)))). unfold ExImmediate.operand. rewrite Y. exact (f_equal (fun w=>StatusBits.field w 0 5) T).
 - apply (C c). refine (conj A (conj D (conj P (conj X _)))). unfold ExImmediate.operand. now rewrite Y.
 - apply (S c). refine (conj A (conj D (conj P (conj X _)))). unfold ExImmediate.operand. rewrite Y. exact (f_equal (fun w=>StatusBits.field w 0 5) T).
Qed.
End PipelineImmediateOp.
