From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative.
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
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutExLoadBits HumaDutExLoadResponse.

From Huma Require Import HumaDutPipelineRetryPins.

Import PipelineRetryPins.
From Huma Require Import HumaDutRobFlags.

From Huma Require Import HumaDutStqWrite.

From Huma Require Import HumaDutPipelineFillStageBus.
Import PipelineFillStageBus.
From Huma Require Import HumaDutPipelineFillPost.
Import PipelineFillPost.

From Huma Require Import HumaDutPipelineFillStay.
Import PipelineFillStay.
Module PipelineFillPort.
Definition ready:=p 196766 161 49.
Definition idx0:=p 194523 16 344.
Definition test:=p 194525 67 244.
Definition mux0:=p 194526 162 46.
Definition mux1:=p 194527 163 176.
Definition mux2:=p 194528 168 198.
Definition mux3:=p 194533 439 454.
Definition mux4:=p 194534 441 1055.
Definition sb (x:RV.expr):=VExprSystemTfCall VSystemTfSigned [x].
Definition slice0 l n i:=tap_expr 1 (t l n i).
Definition go st:=pick st 1 (t ready 4 0)=?1.
Lemma layout:
 atwidth master 2 /\ atwidth v 1 /\ atwidth wr 1 /\
 drives idx0 2 (ExLoadBits.invert (RV.resize 2 (join 2 1 (RV.lit 1 0) (slice0 master 2 0)))) /\
 drives test 1 (VExprBinOp VBinGe (sb (op idx0)) (sb (RV.lit 2 2))) /\
 proper 1 (t ready 4 0) /\ proper 1 (t ready 4 1) /\
 drives mux0 1 (VExprBinOp VBinShr (join 2 1 (slice0 ready 4 0) (slice0 ready 4 1))
  (VExprBinOp VBinMul (slice0 idx0 2 0) (RV.num 1))) /\
 drives mux1 1 (VExprCond (op test) (op mux0) (node 364731)) /\ input_at 364731 1 195 /\
 drives mux2 1 (VExprCond (slice0 idx0 2 1) (op mux1) (node 364732)) /\ input_at 364732 1 196 /\
 atwidth mux3 1 /\ drives mux4 1 (VExprCond (op wr) (op mux2) (op mux3)) /\
 drives take 1 (la (op v) (op mux4)).
Proof. vm_compute;repeat constructor;discriminate. Qed.
Section Signals.
Variables d st:State.
Hypothesis H:observed d st.
Lemma accepted:routed d st -> active st -> flag st (id take)=go st.
Proof.
 intros P [V [W M]].
 destruct layout as (A&B&C&D&E&F&G&I&J&K&T&U&R&X&Y).
 change (word st (id master)=0) in M.
 destruct (PhysicalPc.get _ _ H _ _ _ _ A) as [_ Q]. rewrite M in Q.
 assert (Z0:rd d st (id idx0)=value 2 3).
 { apply (Frame.compute _ _ H _ _ _ _ _ _ D).
   assert (L:proper 1 (t master 2 0)) by (vm_compute;repeat constructor;discriminate).
   pose proof (RobFlags.bit_at _ _ H _ L) as B0.
   assert (L0:pick st 1 (t master 2 0)=0).
   { change (StqWrite.cut (word st (id master)) 0 1=0). rewrite M. reflexivity. }
   rewrite L0 in B0. unfold ev,RV.resize,RV.cast,ExLoadBits.invert,join,slice0.
   cbn [evalExpr sfbits]. unfold ev in B0. rewrite B0. reflexivity. }
 assert (Z1:rd d st (id test)=value 1 1).
 { apply (Frame.compute _ _ H _ _ _ _ _ _ E).
   unfold ev,RV.resize,RV.cast,op,node,sb. cbn [evalExpr sfbits]. unfold rd in Z0. rewrite Z0. reflexivity. }
 assert (Z2:rd d st (id mux0)=value 1 (Z.b2z (go st))).
 { apply (Frame.compute _ _ H _ _ _ _ _ _ I).
   pose proof (RobFlags.bit_at _ _ H _ F) as L. pose proof (RobFlags.bit_at _ _ H _ G) as N.
   unfold ev,RV.resize,RV.cast,join,slice0. cbn [evalExpr sfbits].
   unfold ev in L,N. unfold RV.cast. cbn [evalExpr sfbits]. rewrite L,N. fold (go st).
   assert (Z00:ev d st (tap_expr 1 (t idx0 2 0))=value 1 1).
   { unfold ev,tap_expr,t,ReadZero.t,offset,key,node. cbn [evalExpr sfbits Bus.key].
     unfold rd in Z0. rewrite Z0. reflexivity. }
   unfold ev in Z00. rewrite Z00. destruct (go st),(pick st 1 (t ready 4 1)=?1);reflexivity. }
 assert (A1:0<=Z.b2z (go st)<2^1) by (destruct (go st);cbn;lia).
 pose proof (Select.mux_value _ _ H _ _ _ _ _ _ _ _ J ltac:(lia) A1 Z1 Z2 (P _ _ _ K)) as Z3.
 assert (A2:ev d st (slice0 idx0 2 1)=value 1 1).
 { unfold ev,slice0,tap_expr,t,ReadZero.t,offset,key,node. cbn [evalExpr sfbits Bus.key].
   unfold rd in Z0. rewrite Z0. reflexivity. }
 pose proof (Select.mux_value _ _ H _ _ _ _ _ _ _ _ T ltac:(lia) A1 A2 Z3 (P _ _ _ U)) as Z4.
 pose proof (tap_bit _ _ H _ _ _ B) as BV. pose proof (tap_bit _ _ H _ _ _ C) as CW.
 change (flag st (id v)=true) in V. change (flag st (id wr)=true) in W.
 assert (A3:flag st (id mux4)=go st).
 { unfold flag. rewrite (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ _ _ ltac:(lia) X CW
    (conj A1 Z4) (PhysicalPc.get _ _ H _ _ _ _ R)),W. destruct (go st);reflexivity. }
 rewrite (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ Y BV
   (tap_bit _ _ H _ _ _ (width_of _ _ _ X)))),V,A3. reflexivity.
Qed.
End Signals.
End PipelineFillPort.
