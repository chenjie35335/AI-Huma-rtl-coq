From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge
 HumaDutEdgeRetire HumaDutReadLanes HumaDutRobDoneBase HumaDutTrapAgreement.
Import Bus LoadLogic ReadZero Pack Select.
From Huma Require Import HumaDutStateNextPlan HumaDutStateNextBase HumaDutStateNextStep
 HumaDutCapture HumaDutCapture1 HumaDutDest HumaDutDestTrace HumaDutPrfBank HumaDutPrfPort
 HumaDutPrf HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory LatestVisibleWrite.
From Huma Require Import HumaDutStateNextCondition HumaDutStateNextHistory.
Module StateNextMap.
Record path := Path {
  arch : Z; oldtag : Z; compares : list link; requests : list link;
  inverted : link; incremented : link; lowest : link; active : link;
  masked : list link; merged : list link; result : link }.
Definition atn xs n := nth n xs (L 0 0 0).
Definition request x := tree_of 1 (map op (requests x)).
Definition land a b : RV.expr := VExprBinOp VBinBAnd a b.
Definition lor a b : RV.expr := VExprBinOp VBinBOr a b.
Definition spread b :=
  let pair := join 2 1 b b in join 7 4 (join 3 2 b pair) (join 4 2 pair pair).
Definition sel x i := t (lowest x) 8 (Z.of_nat i).
Definition lane x i :=
  drives (atn (compares x) i) 1 (test (tap_expr 6 (Dest.tag i)) (RV.lit 6 (arch x))) /\
  drives (atn (requests x) i) 1 (land (tap_expr 1 (Dest.live i)) (op (atn (compares x) i))) /\
  drives (atn (masked x) i) 7 (land (tap_expr 7 (Prf.operand (7-i))) (spread (tap_expr 1 (sel x i)))).
Definition combined x n :=
  match n with O => atn (masked x) 0 | S j => atn (merged x) j end.
Definition combine_step x i := drives (atn (merged x) i) 7
  (lor (op (combined x i)) (op (atn (masked x) (S i)))).
Fixpoint all (P:nat->Prop) n := match n with O=>True | S i => P i /\ all P i end.
Lemma use_all P n : all P n -> forall i, (i<n)%nat -> P i.
Proof.
  induction n as [|n IH];[intros _ i I;lia|].
  intros [A B] i I. destruct (Nat.eq_dec i n);[now subst|apply (IH B);lia].
Qed.
Definition verified x :=
  List.length (requests x) = 8%nat /\ 0 < arch x < 32 /\
  all (lane x) 8 /\
  drives (inverted x) 8 (VExprUniOp VUniNeg (RV.resize 8 (request x))) /\
  drives (incremented x) 8 (VExprBinOp VBinAdd (op (inverted x)) (RV.lit 8 1)) /\
  drives (lowest x) 8 (land (request x) (op (incremented x))) /\
  drives (active x) 1 (VExprUniOp VUniOr (request x)) /\
  all (combine_step x) 7 /\
  drives (result x) 7 (VExprCond (op (active x)) (op (combined x 7)) (node (oldtag x))).
Fixpoint checked xs := match xs with []=>True | x::tl => verified x /\ checked tl end.
End StateNextMap.
