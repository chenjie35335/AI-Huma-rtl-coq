From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutReadRoute.
Import PrfEdge.

From Huma Require Import HumaDutStatusBits.
From Huma Require Import HumaDutExAluEnable.
From Huma Require Import HumaDutCapture HumaDutStqWrite.

From Huma Require Import HumaDutStqFastTypeQBHeldRegister.

From Huma Require Import HumaDutStqFastTypeQBHeldStage HumaDutStqFastTypeQBHeldUnit1
 HumaDutStqFastTypeQBHeldUnit3 HumaDutPipelineWakeDivIssue HumaDutStqFastTypeQBWakePipe
 HumaDutPipelineWakeForward HumaDutExDivTag.
Module PipelineWakeInput.
Import StatusBits ExAluEnable StqFastTypeQBHeldStage.
Definition check p := VExprBinOp VBinShr (RV.lit 32 32768)
  (VExprBinOp VBinMul (tap_expr 5 (typ p)) (RV.lit 32 1)).
Lemma pushed st after p : PrfEdge.timing st after -> setup p ->
 drives (type_ok p) 1 (check p) ->
 flag st (id (issue p)) = true /\ field (word st (id (uop p))) 0 5 = 15 ->
  flag st (id (fire p)) = true /\ word after (id (valid p)) = 1.
Proof.
  intros (d & a & H & _ & R & J & U) (T & I & W & _ & _ & M & _ & B & C & D & F & _) A [O Y].
  pose proof (proj2 (good_tap _ _ H 5 _ ltac:(lia) T)) as V.
  change (pick st 5 (typ p)) with (field (word st (id (uop p))) 0 5) in V. rewrite Y in V.
  assert (X:PhysicalGuard.read d st (id (type_ok p)) true).
  { apply (Frame.compute _ _ H _ _ _ _ _ _ A).
    unfold ev,check,RV.resize,RV.cast. cbn [evalExpr]. fold (ev d st). rewrite V. reflexivity. }
  pose proof (tap_bit _ _ H _ _ _ I) as Q. rewrite O in Q.
  pose proof (logical _ _ H _ _ _ true true B Q X) as E.
  split;[exact (ReadRoute.bit_value _ _ _ true E)|].
  pose proof (tap_bit _ _ H _ _ _ W) as P.
  assert (L:PhysicalGuard.read d st (id (nxt p)) true).
  { apply (Frame.compute _ _ H _ _ _ _ _ _ C).
    unfold ev,op,node,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in P. unfold rd in E.
    rewrite P,E. destruct (flag st (id (held p)));reflexivity. }
  pose proof (masked_value _ _ H _ 1 _ true 1 D ltac:(lia) ltac:(lia) R L) as Z.
  rewrite (proj1 (typed _ _ H _ _ _ _ M)) in Z.
  pose proof (Capture.capture _ _ _ J U _ _ _ F) as K.
  change (word after (id (valid p)) = word st (id (enable p))) in K.
  rewrite K. unfold word. rewrite Z. reflexivity.
Qed.
Definition socket (b:bool):=if b then StqFastTypeQBHeldUnit3.port else StqFastTypeQBHeldUnit1.port.
Definition unit (b:bool):=if b then 3%nat else 1%nat.
Definition result st b:=ExDivTag.tag st (PipelineWakeForward.tags b).
Theorem loaded st after b : PrfEdge.timing st after ->
 PipelineWakeDivIssue.accepted st (unit b) ->
 let p:=socket b in flag st (id (fire p))=true /\ word after (id (valid p))=1 /\
 snd (fst (result after b))=PipelineWakeDivIssue.dest st (unit b) /\ snd (result after b)=true.
Proof.
 intros T [_ [E [C Y]]] p.
 destruct b.
 - unfold p,socket. destruct StqFastTypeQBHeldUnit3.wired as (S0&_&_&D&V&_&A).
   destruct (pushed _ _ _ T S0 ltac:(vm_compute;reflexivity) (conj E C)) as [F W].
   split;[exact F|]. split;[exact W|].
   pose proof (StqFastTypeQBHeldRegister.latched _ _ _ _ _ _ T D V _ _ _ _ A) as R.
   rewrite F in R. split;[exact R|].
   pose proof (StqFastTypeQBWakePipe.sampled _ _ _ _ _ _ 16780 (L 236821 849 849) T D V
    ltac:(vm_compute;repeat split;auto;try discriminate) ltac:(vm_compute;repeat split;auto;try discriminate) F) as K.
   change (word after 236821=StqWrite.cut (word st 16780) 126 1) in K.
   change (StqWrite.cut (word st 16780) 126 1=1) in Y.
   change ((word after 236821=?1)=true). now rewrite K,Y.
 - unfold p,socket. destruct StqFastTypeQBHeldUnit1.wired as (S0&_&_&D&V&_&A).
   destruct (pushed _ _ _ T S0 ltac:(vm_compute;reflexivity) (conj E C)) as [F W].
   split;[exact F|]. split;[exact W|].
   pose proof (StqFastTypeQBHeldRegister.latched _ _ _ _ _ _ T D V _ _ _ _ A) as R.
   rewrite F in R. split;[exact R|].
   pose proof (StqFastTypeQBWakePipe.sampled _ _ _ _ _ _ 16463 (L 236705 849 733) T D V
    ltac:(vm_compute;repeat split;auto;try discriminate) ltac:(vm_compute;repeat split;auto;try discriminate) F) as K.
   change (word after 236705=StqWrite.cut (word st 16463) 126 1) in K.
   change (StqWrite.cut (word st 16463) 126 1=1) in Y.
   change ((word after 236705=?1)=true). now rewrite K,Y.
Qed.
End PipelineWakeInput.
