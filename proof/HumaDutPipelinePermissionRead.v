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
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutExLoadMux.
Import ExLoadMux.
From Huma Require Import HumaDutStqPack HumaDutExLoadRob HumaDutLdTrace.
From Huma Require Import HumaDutPtwNextLineArray HumaDutWalkNext HumaDutMatchFtqLogic.
From Huma Require Import HumaDutPtwNextDrob HumaDutStqWrite.
From Huma Require Import HumaDutPipelineDrobMatrix HumaDutPtwNextDrobRead HumaDutPtwNextHit.
From Huma Require Import HumaDutPipelineDrobGate.
From Huma Require Import HumaDutPipelineDrobRead.
Module PipelinePermissionRead.
Import Select ArbBus PipelineDrobGate PipelineDrobMatrix.
Local Opaque array bank.
Section Port.
Variables (i:nat) (r x y:ReadZero.link).
Let addr:=t r 147 27.
Let epoch:=t r 147 26.
Let port:=VExprBinOp VBinShr (expr array) (VExprBinOp VBinMul (tap_expr 7 addr) (RV.num 1)).
Hypothesis row:id r=Dest.row i.
Hypothesis drive:drives x 1 port.
Hypothesis A0:proper 7 addr.
Hypothesis E0:proper 1 epoch.
Hypothesis X0:atwidth x 1.
Hypothesis Y0:atwidth y 1.
Hypothesis G:drives y 1 (VExprBinOp VBinEq (node (id x)) (tap_expr 1 epoch)).
Hypothesis gate:id y=id (PtwDrobRead.gate i).
Lemma read d st : observed d st -> word st (id x)=word st (bank (PtwDrob.robno st i)).
Proof.
 intros H.
 destruct (good_tap _ _ H 7 addr ltac:(lia) A0) as [Q D].
 set (q:=pick st 7 addr) in *. change (0<=q<128) in Q.
 pose proof (ArbBus.slice d st array q 1 _ H registers
    ltac:(lia) ltac:(lia) ltac:(rewrite total;lia) (layout _ Q)) as F.
 destruct (ArbBus.evaluate _ _ _ H registers) as [V A]. rewrite total in V,A.
 assert (R:ev d st (RV.resize 1 port)=value 1 (Z.shiftr (val st array mod 2^128) q mod 2^1)).
 { unfold ev,RV.resize,RV.cast,port in *. cbn [evalExpr sfbits]. rewrite A,D.
   change (Sret (HMapBits (szBAnd
    (Build_SZ (Z.shiftr (val st array mod 2^128)
      (((q mod 2^7)*1) mod 2^32) mod 2^1) 1 false)
    (Build_SZ (2^1-1) 1 false))) = value 1 (Z.shiftr (val st array mod 2^128) q mod 2^1)).
   rewrite (Z.mod_small q (2^7) ltac:(lia)),Z.mul_1_r,(Z.mod_small q (2^32) ltac:(lia)).
   rewrite Pack.mask by (try lia;apply Z.mod_pos_bound;lia). reflexivity. }
 pose proof (compute _ _ H (id x) 1 (page x) (idx x) _ _ drive R) as B.
 unfold PtwDrob.robno. rewrite <-row. change (word st (id x)=word st (bank q)).
 refine (eq_trans _ (eq_trans (PipelineDrobRead.part _ q ltac:(lia) V) F)).
 unfold word at 1. rewrite (WbBase.observed_pin _ _ (id x) _ _ B). reflexivity.
Qed.

Lemma same init env s j : DutTrace.legal init env s j ->
 let st:=fst (s j) in word st (bank (PtwDrob.robno st i))=bitSlice (word st (Dest.row i)) 26 27 ->
 PtwDrobRead.same st i=true.
Proof.
 intros L st D. destruct (ExLoadMux.frame _ _ _ _ L) as [d [H U]]. fold st in H.
 pose proof (PtwHit.equal d st H (id y) (page y) (idx y) 1 (node (id x)) (tap_expr 1 epoch) _ _
   G (PhysicalPc.get _ _ H (id x) 1 (page x) (idx x) X0)
   (good_tap _ _ H 1 epoch ltac:(lia) E0)) as R.
 rewrite <-row in D. change (word st (bank (PtwDrob.robno st i))=pick st 1 epoch) in D.
 rewrite (read _ _ H),D,Z.eqb_refl in R.
 pose proof (tap_bit _ _ H (id y) (page y) (idx y) Y0) as T.
 unfold PtwDrobRead.same. rewrite <-gate. destruct (flag st (id y));[reflexivity|].
 unfold PhysicalGuard.read in R,T. rewrite R in T. discriminate.
Qed.
End Port.
Theorem all_slots init env s j i : DutTrace.legal init env s j -> (i<8)%nat ->
 let st:=fst (s j) in word st (bank (PtwDrob.robno st i))=bitSlice (word st (Dest.row i)) 26 27 ->
 PtwDrobRead.same st i=true.
Proof.
 intros L I. destruct i;[exact (PipelineDrobRead.same _ _ _ _ L)|].
 destruct i;[refine (same 1%nat (ReadZero.L 57966 217 43) (ReadZero.L 199260 218 907) (ReadZero.L 199267 228 4) _ _ _ _ _ _ _ _ _ _ _ _ L);vm_compute;repeat constructor;discriminate|].
 destruct i;[refine (same 2%nat (ReadZero.L 57983 217 44) (ReadZero.L 199422 219 299) (ReadZero.L 199430 231 4) _ _ _ _ _ _ _ _ _ _ _ _ L);vm_compute;repeat constructor;discriminate|].
 destruct i;[refine (same 3%nat (ReadZero.L 57999 217 45) (ReadZero.L 199583 219 711) (ReadZero.L 199591 234 4) _ _ _ _ _ _ _ _ _ _ _ _ L);vm_compute;repeat constructor;discriminate|].
 destruct i;[refine (same 4%nat (ReadZero.L 58015 217 46) (ReadZero.L 199745 220 140) (ReadZero.L 199752 237 4) _ _ _ _ _ _ _ _ _ _ _ _ L);vm_compute;repeat constructor;discriminate|].
 destruct i;[refine (same 5%nat (ReadZero.L 58031 217 47) (ReadZero.L 199906 220 557) (ReadZero.L 199914 240 4) _ _ _ _ _ _ _ _ _ _ _ _ L);vm_compute;repeat constructor;discriminate|].
 destruct i;[refine (same 6%nat (ReadZero.L 58047 217 48) (ReadZero.L 200069 221 0) (ReadZero.L 200077 243 4) _ _ _ _ _ _ _ _ _ _ _ _ L);vm_compute;repeat constructor;discriminate|].
 destruct i;[refine (same 7%nat (ReadZero.L 58063 217 49) (ReadZero.L 200231 221 423) (ReadZero.L 200238 246 5) _ _ _ _ _ _ _ _ _ _ _ _ L);vm_compute;repeat constructor;discriminate|].
 lia.
Qed.
End PipelinePermissionRead.
