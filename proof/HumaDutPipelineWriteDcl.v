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
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutPipelineWriteIndex HumaDutStqFastTypeQBHeldFeedback HumaDutRobFlags.
From Huma Require Import HumaDutPipelineWriteL3 HumaDutPipelineWriteRows.
From Huma Require Import HumaDutPipelineWriteLaunch.
Module PipelineWriteDcl.
Import PipelineWriteL3.
Definition access (i:nat):=match i with
 | 14%nat=>(L 94262 122 706,L 280999 338 59)
 | 15%nat=>(L 94287 122 776,L 280997 348 51)
 | 16%nat=>(L 94313 122 846,L 280995 355 633)
 | _=>(L 94338 156 505,L 177378 359 572)
 end.
Definition top i:=t (snd (PipelineWriteIndex.route i)) 32 31.
Definition aligned i:=let p:=path i in
 atwidth (d p) 1 /\ proper 1 (top i) /\ atwidth (snd (access i)) 2 /\
 drives (fst (access i)) 1 (VExprUniOp VUniNot (tap_expr 1 (top i))) /\
 drives (k p) 1 (la (op (d p)) (op (fst (access i)))) /\
 drives (r p) 1 (VExprUniOp VUniNot (op (snd (access i)))).
Lemma verify i:(14<=i<18)%nat -> aligned i.
Proof.
 intro I. assert (A:i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) by lia.
 destruct A as [->|[->|[->| ->]]];vm_compute;repeat constructor;discriminate.
Qed.
Lemma replay a st b c:observed a st -> atwidth b 2 -> drives c 1 (VExprUniOp VUniNot (op b)) ->
 flag st (id c)=true -> word st (id b)=0.
Proof.
 intros H B D F. destruct (PhysicalPc.get _ _ H _ _ _ _ B) as [T E].
 assert (K:PhysicalGuard.read a st (id c) (word st (id b)=?0)).
 { apply (compute _ _ H _ _ _ _ _ _ D).
   unfold ev,op,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in E. rewrite E.
   assert (X:word st (id b)=0 \/ word st (id b)=1 \/ word st (id b)=2 \/ word st (id b)=3) by lia.
   destruct X as [->|[->|[->| ->]]];reflexivity. }
 rewrite (ReadRoute.bit_value _ _ _ _ K) in F. now apply Z.eqb_eq.
Qed.
Definition returned st q i:=
 flag st (id (d (path i)))=true /\ pick st 1 (top i)=0 /\ word st (id (snd (access i)))=0 /\
 PipelineWriteIndex.response st i=q /\ flag st (PipelineWriteRows.bank true q)=true.
Theorem decoded a st q i:observed a st -> (14<=i<18)%nat -> PipelineWriteLaunch.dcl st q i ->
 returned st q i.
Proof.
 intros H I [_ [Eq [Z [F R]]]]. destruct (verify i I) as (A&B&C&D&G&T).
 destruct (StqFastTypeQBHeldFeedback.high _ _ H _ _ _ G A (width_of _ _ _ D) F) as [V W].
 split;[exact V|]. split.
 - assert (X:PhysicalGuard.read a st (id (fst (access i))) (negb (pick st 1 (top i)=?1))).
   { apply (compute _ _ H _ _ _ _ _ _ D).
     pose proof (RobFlags.bit_at _ _ H _ B) as Y. unfold ev,RV.resize,RV.cast in *. cbn [evalExpr] in *.
     rewrite Y. destruct (pick st 1 (top i)=?1);reflexivity. }
   rewrite (ReadRoute.bit_value _ _ _ _ X),negb_true_iff,Z.eqb_neq in W.
   pose proof (proj1 (good_tap _ _ H 1 _ ltac:(lia) B)) as Q. lia.
 - exact (conj (replay _ _ _ _ H C T R) (conj Eq Z)).
Qed.
End PipelineWriteDcl.
