From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutSelect HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.

Import Bus ReadZero.

From Huma Require Import HumaDutExLoadMux.
Import ExLoadMux.
From Huma Require Import HumaDutPipelineLoadWordBank HumaDutExLoadPort.
Module PipelineLoadWordPort.
Import ExLoadPort.
Import Select.
Definition wired c :=
  drives (index7 c) 7 (ExLoadPort.index_expr (id (addr c))) /\
  drives (allowed c) 1 (ExLoadPort.legal_index (id (index7 c))) /\
  drives (shifted c) 32 (PipelineLoadWordBank.shift (id (index7 c))) /\
  drives (inner c) 32 (VExprCond (op (allowed c)) (op (shifted c)) (op (fill1 c))) /\
  drives (outer c) 32 (VExprCond (ExLoadPort.high (id (index7 c))) (op (inner c)) (op (fill2 c))) /\
  filler (fill1 c) /\ filler (fill2 c).
Section Frame.
Variables d st : State.
Hypothesis H : observed d st.
Lemma access c a : wired c -> routed d st ->
  0 <= a < 64 -> rd d st (id (addr c)) = value 6 a ->
  word st (id (outer c)) = PipelineLoadWordBank.read st a.
Proof.
  intros (I & C & X & M & Y & T & F) U A R.
  destruct (ExLoadPort.decode d st _ _ A R) as [J N].
  pose proof (compute _ _ H _ _ _ _ _ _ I J) as Ind.
  destruct (ExLoadPort.controls d st _ _ A Ind) as [Q [G L]].
  pose proof (compute _ _ H _ _ _ _ _ _ C L) as K.
  destruct (PipelineLoadWordBank.access _ _ H _ _ A Q) as [V S].
  pose proof (compute _ _ H _ _ _ _ _ _ X S) as Raw.
  pose proof (mux_value _ _ H _ _ _ _ _ _ _ _ M ltac:(lia) V K Raw (U _ _ _ T)) as Mid.
  pose proof (mux_value _ _ H _ _ _ _ _ _ _ _ Y ltac:(lia) V G Mid (U _ _ _ F)) as Result.
  exact (ExLoadMux.write _ _ H _ _ _ (width_of _ _ _ Y) Result).
Qed.
End Frame.
Definition ports:=[
 Port (L 95513 486 192) (L 176953 487 230) (L 176954 494 1) (L 176955 836 652) (L 176956 837 241) (L 176957 837 615) (L 364152 0 1830) (L 364153 0 1831);
 Port (L 95511 486 194) (L 176934 488 3) (L 176935 496 1) (L 176936 836 651) (L 176937 837 240) (L 176938 837 614) (L 364148 0 1826) (L 364149 0 1827);
 Port (L 95509 486 196) (L 176914 489 3) (L 176915 498 1) (L 176916 836 650) (L 176917 837 239) (L 176918 837 613) (L 364144 0 1822) (L 364145 0 1823);
 Port (L 95507 486 198) (L 176897 490 3) (L 176898 500 1) (L 176899 836 649) (L 176900 837 238) (L 176901 837 612) (L 364140 0 1818) (L 364141 0 1819)].
Lemma verified:Forall wired ports.
Proof. repeat (apply Forall_cons;[vm_compute;repeat constructor;discriminate|]);constructor. Qed.
End PipelineLoadWordPort.
