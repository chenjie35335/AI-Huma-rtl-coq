From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus HumaDutSlots
  HumaDutSlotsBank0 HumaDutPack HumaDutSelect HumaDutCapture HumaDutCapture0
  HumaDutPc HumaDutDest.
Import Frame NativeStore Bus Capture PhysicalPc.
From Huma Require Import HumaDutNpc HumaDutPriority HumaDutEdge HumaDutEdgeRetire.
Import Npc.
From Huma Require Import HumaDutCsrEvent HumaDutLoadCore.
From Huma Require Import HumaDutNpcFault HumaDutNpcEvent.
Import LoadLogic.
From Huma Require Import HumaDutLoadFetch HumaDutLoadDecode HumaDutLoadHistory
  HumaDutLdClass HumaDutNpcFetch HumaDutReadRoute.
From Huma Require Import HumaDutSeqDecode HumaDutSeqFetch HumaDutFetchLine.
From Huma Require Import HumaDutSeqCompare.
From Huma Require Import HumaDutSeqBranches HumaDutSeqFault HumaDutReadTree.
From Huma Require Import HumaDutSeqTotal HumaDutUValue.
Import SeqCompare.
From Huma Require Import HumaDutNpcNextStep HumaDutPipelineZicsrReadState HumaDutReadZero.
Module PipelineBranchAlign.
Definition direct m p imm:=
 let a:=(imm+p) mod 2^32 in
 if bitSlice m 2 3=?1 then bitSlice a 0 1=?0 else bitSlice a 0 2=?0.
Definition indirect m a imm:=
 if bitSlice m 2 3=?1 then true else bitSlice ((a+imm) mod 2^32) 1 2=?0.
Section Gates.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation B := (PhysicalGuard.read d st).
Let c:=bitSlice (word st 232775) 2 3=?1.
Lemma sizes: B 215355 false /\ B 215334 (negb c) /\ B 215314 c /\ B 215319 false.
Proof.
 set (m:=Tap 232775 32 (Some 2) 846 809).
 destruct (good_tap d st H 1 m ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate)) as [R M].
 assert (P:rd d st 215069=value 6 (if c then 16 else 32)).
 { apply (compute _ _ H 215069 6 11 62 (VExprCond (tap_expr 1 m) (RV.lit 6 16) (RV.lit 6 32)) _
     ltac:(vm_compute;reflexivity)).
   unfold ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in M. rewrite M.
   change (pick st 1 m=?1) with c. unfold c.
   change (bitSlice (word st 232775) 2 3) with (pick st 1 m).
   destruct (ReadZero.bool1 _ R) as [[] X];rewrite X;reflexivity. }
 unfold rd in P. split.
 - apply (compute _ _ H 215355 1 42 273
     (VExprBinOp VBinEq (RV.lit 7 64) (join 7 6 (RV.lit 1 0) (node 215069))) _ ltac:(vm_compute;reflexivity)).
   unfold ev,RV.resize,RV.cast,join,node. cbn [evalExpr sfbits]. rewrite P. destruct c;reflexivity.
 - split.
   + apply (compute _ _ H 215334 1 42 272 (VExprBinOp VBinEq (RV.lit 6 32) (node 215069)) _ ltac:(vm_compute;reflexivity)).
     unfold ev,RV.resize,RV.cast,node. cbn [evalExpr sfbits]. rewrite P. destruct c;reflexivity.
   + split.
     * apply (compute _ _ H 215314 1 42 270 (VExprBinOp VBinEq (RV.lit 6 16) (node 215069)) _ ltac:(vm_compute;reflexivity)).
       unfold ev,RV.resize,RV.cast,node. cbn [evalExpr sfbits]. rewrite P. destruct c;reflexivity.
     * apply (compute _ _ H 215319 1 42 271 (VExprBinOp VBinEq (RV.lit 6 8) (node 215069)) _ ltac:(vm_compute;reflexivity)).
       unfold ev,RV.resize,RV.cast,node. cbn [evalExpr sfbits]. rewrite P. destruct c;reflexivity.
Qed.
Lemma low: B 215107 (bitSlice (word st 227995) 0 2=?0) /\
 B 215118 (bitSlice (word st 227995) 0 1=?0) /\
 B 215289 (bitSlice (word st 212477) 1 2=?0) /\ B 215304 true.
Proof.
 split.
 - set (t:=Tap 227995 32 (Some 0) 468 5).
   destruct (good_tap _ _ H 2 t ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate)) as [X V].
   apply (compute _ _ H 215107 1 471 58 (VExprUniOp VUniNot (tap_expr 2 t)) _ ltac:(vm_compute;reflexivity)).
   unfold ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in V. rewrite V.
   change (bitSlice (word st 227995) 0 2) with (pick st 2 t).
   assert (A:pick st 2 t=0 \/ pick st 2 t=1 \/ pick st 2 t=2 \/ pick st 2 t=3) by lia.
   destruct A as [->|[->|[->| ->]]];reflexivity.
 - split.
   + set (t:=Tap 227995 32 (Some 0) 468 5).
     destruct (good_tap _ _ H 1 t ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate)) as [X V].
     apply (compute _ _ H 215118 1 471 59 (VExprUniOp VUniNeg (RV.resize 1 (tap_expr 1 t))) _ ltac:(vm_compute;reflexivity)).
     unfold ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in V. rewrite V.
     change (bitSlice (word st 227995) 0 1) with (pick st 1 t).
     destruct (ReadZero.bool1 _ X) as [[] ->];reflexivity.
   + split.
     * set (t:=Tap 212477 32 (Some 1) 826 343).
       destruct (good_tap _ _ H 1 t ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate)) as [X V].
       apply (compute _ _ H 215289 1 826 492 (VExprUniOp VUniNot (join 2 1 (tap_expr 1 t) (RV.lit 1 0))) _
         ltac:(vm_compute;reflexivity)).
       unfold ev,RV.resize,join,RV.cast. cbn [evalExpr sfbits]. unfold ev in V. rewrite V.
       change (bitSlice (word st 212477) 1 2) with (pick st 1 t).
       destruct (ReadZero.bool1 _ X) as [[] ->];reflexivity.
     * apply (compute _ _ H 215304 1 0 484 (VExprUniOp VUniNeg (RV.resize 1 (RV.lit 1 0))) _
         ltac:(vm_compute;reflexivity)). reflexivity.
Qed.
Lemma choose k p n g a b x y z:
 row_at cells p n=Some (assignment k 1 (VExprCond (node g) (node a) (node b))) ->
 B g x -> B a y -> B b z -> B k (if x then y else z).
Proof.
 intros M C A D. exact (ReadTree.select_bit _ _ H _ _ _ _ _ _ _ _ _ M C
  (ReadTree.good_bit _ _ _ _ A) (ReadTree.good_bit _ _ _ _ D)).
Qed.
Theorem circuit:
 flag st 215170=direct (word st 232775) (word st 104617) (word st 21386) /\
 flag st 215360=indirect (word st 232775) (SeqCompare.a st) (word st 21386).
Proof.
 destruct sizes as (M64&M32&M16&M8). destruct low as (A&B1&C&D).
 pose proof (choose 215136 473 316 _ _ _ _ _ _ ltac:(vm_compute;reflexivity) M16 B1 M8) as X1.
 pose proof (choose 215156 475 285 _ _ _ _ _ _ ltac:(vm_compute;reflexivity) M32 A X1) as X2.
 pose proof (choose 215170 478 199 _ _ _ _ _ _ ltac:(vm_compute;reflexivity) M64
    (tap_bit _ _ H 215092 471 57 ltac:(vm_compute;auto)) X2) as X.
 pose proof (choose 215326 94 944 _ _ _ _ _ _ ltac:(vm_compute;reflexivity) M16 D M8) as Y1.
 pose proof (choose 215345 826 622 _ _ _ _ _ _ ltac:(vm_compute;reflexivity) M32 C Y1) as Y2.
 pose proof (choose 215360 826 740 _ _ _ _ _ _ ltac:(vm_compute;reflexivity) M64
    (tap_bit _ _ H 215279 826 491 ltac:(vm_compute;auto)) Y2) as Y.
 pose proof (UValue.add _ _ H _ _ (get _ _ H 21386 32 465 217 ltac:(vm_compute;auto))
   (get _ _ H 104617 32 105 115 ltac:(vm_compute;auto))) as Add.
 rewrite (ReadRoute.bit_value _ _ _ _ X),(ReadRoute.bit_value _ _ _ _ Y),
  (NpcNextStep.add_reg _ _ H),(UValue.pin_value _ _ H 227995 468 5 _ ltac:(vm_compute;auto) (proj2 Add)).
 unfold direct,indirect. fold c. destruct c;split;reflexivity.
Qed.
End Gates.
Theorem trace init env s j:DutTrace.legal init env s (S j) ->
 let st:=fst(s(S j)) in let old:=fst(s j) in let i:=Slots.slot(env(S j)) in
 flag st 215170=direct (word old 235483) (prior old i pc pc_in) (word st 21386) /\
 flag st 215360=indirect (word old 235483) (SeqCompare.a st) (word st 21386).
Proof.
 intros L st old i. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (circuit d st H) as [X Y].
 pose proof (proj1 (PipelineZicsrReadState.capture _ _ _ _ L)) as M.
 pose proof (proj2 (Priority.capture _ _ _ _ L pc pc_in pc_checked pc_ff)) as [_ P].
 change (sfind 104617 st=Sret (HMapBits (Build_SZ (prior old i pc pc_in) 32 false))) in P.
 assert (A:word st 104617=prior old i pc pc_in) by (unfold word;rewrite P;reflexivity).
 change (word st 232775=word old 235483) in M. now rewrite X,Y,M,A.
Qed.
End PipelineBranchAlign.
