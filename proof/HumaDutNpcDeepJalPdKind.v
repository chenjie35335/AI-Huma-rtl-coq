From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutReadZero.
Import Bus ReadZero.

From Huma Require Import HumaDutLoadCore.

Import LoadLogic.

From Huma Require Import HumaDutNpcNextCond HumaDutNpcDeepIqBranch HumaDutCsrIrq HumaDutReadRoute.

Module NpcDeepJalPdKind.

Definition category l:=Tap 160399 617 (Some (272+2*l)) 105 690.
Definition hint l:=Tap 172939 846 (Some (32+l)) 310 114.
Definition kind st l:=pick st 2 (category l).
Definition jmp l:=ReadZero.L (277468-3*l) 110 (Z.to_nat (270-2*l)).
Definition cond l:=ReadZero.L (277469-3*l) 110 (Z.to_nat (271-2*l)).
Definition indirect l:=ReadZero.L (nth (Z.to_nat l) [173094;173100;173106;173113;173119;173126;173134;173140] 0) 110 (Z.to_nat (208+2*l)).
Definition relative l:=ReadZero.L (nth (Z.to_nat l) [172974;172975;172977;172978;172979;172981;172982;172984] 0) 116 (Z.to_nat (15-l)).
Definition unknown l:=366609-l.
Definition sel l:=join 3 2 (op (cond l)) (join 2 1 (op (indirect l)) (op (jmp l))).
Definition decision l:=let x:=sel l in
 VExprCond (VExprBinOp VBinBAnd x (VExprBinOp VBinSub x (RV.lit 3 1))) (node (unknown l))
 (VExprCond (NpcNextCond.pickbit x 2) (tap_expr 1 (hint l))
 (VExprCond (NpcNextCond.pickbit x 1) (RV.lit 1 1)
 (VExprCond (NpcNextCond.pickbit x 0) (RV.lit 1 1) (RV.lit 1 0)))).
Definition cert l :=
 proper 2 (category l) /\ proper 1 (hint l) /\ input_at (unknown l) 1 (Z.to_nat (2005-l)) /\
 drives (jmp l) 1 (VExprBinOp VBinEq (tap_expr 2 (category l)) (RV.lit 2 3)) /\
 drives (indirect l) 1 (VExprBinOp VBinEq (tap_expr 2 (category l)) (RV.lit 2 2)) /\
 drives (cond l) 1 (VExprBinOp VBinEq (tap_expr 2 (category l)) (RV.lit 2 1)) /\
 drives (relative l) 1 (VExprBinOp VBinLOr (op (cond l)) (op (jmp l))) /\
 row_at cells 318 (Z.to_nat (858-l))=Some (assignment (277467-3*l) 1 (decision l)).
Lemma wires l : 0<=l<8 -> cert l.
Proof.
 intro L. assert (E:l=Z.of_nat (Z.to_nat l)) by lia. rewrite E. remember (Z.to_nat l) as n.
 do 8 (destruct n;[vm_compute;repeat constructor;discriminate|]);lia.
Qed.
Definition taken st l:=flag st (277467-3*l).
Lemma jal d st l : observed d st -> routed d st -> 0<=l<8 -> kind st l=3 ->
 taken st l=true /\ flag st (id (relative l))=true.
Proof.
 intros H U L X. destruct (wires _ L) as (T&P&A&J&I&B&R&D).
 pose proof (good_tap d st H 2 _ ltac:(lia) T) as K. fold (kind st l) in K. rewrite X in K.
 pose proof (NpcDeepIqBranch.equal _ _ H _ 2 _ _ _ 3 J K ltac:(split;[lia|reflexivity])) as E.
 pose proof (NpcDeepIqBranch.equal _ _ H _ 2 _ _ _ 2 I K ltac:(split;[lia|reflexivity])) as F.
 pose proof (NpcDeepIqBranch.equal _ _ H _ 2 _ _ _ 1 B K ltac:(split;[lia|reflexivity])) as G.
 split;[|exact (ReadRoute.bit_value _ _ _ _ (CsrIrq.lor d st H _ _ _ _ _ _ _ R G E))].
 destruct (U _ _ _ A) as [v V]. pose proof (proj2 (good_tap d st H 1 _ ltac:(lia) P)) as M.
 assert (Y:PhysicalGuard.read d st (277467-3*l) true).
 { apply (compute d st H _ _ _ _ _ _ D).
   unfold ev,decision,NpcNextCond.pickbit,RV.resize,RV.cast. cbn [evalExpr]. fold (ev d st).
   rewrite M. unfold ev,sel,join,op,RV.cast,node. cbn [evalExpr].
   unfold PhysicalGuard.read in E,F,G. unfold rd in V. rewrite V,!E,!F,!G. reflexivity. }
 exact (ReadRoute.bit_value _ _ _ _ Y).
Qed.
End NpcDeepJalPdKind.
