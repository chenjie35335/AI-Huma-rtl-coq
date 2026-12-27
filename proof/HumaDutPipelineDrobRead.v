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
Module PipelineDrobRead.
Import Select ArbBus PipelineDrobGate PipelineDrobMatrix.
Local Opaque array bank.
Lemma part x o : 0<=o -> 0<=x<2^128 ->
  Z.shiftr (x mod 2^128) o mod 2^1 = StqWrite.cut x o 1.
Proof.
 intros O V. rewrite (Z.mod_small _ _ V). unfold StqWrite.cut.
 rewrite bitSlice_alt by lia. unfold bitSlice'. rewrite <- Z.shiftr_div_pow2 by lia.
 replace (o+1-o) with 1 by lia. reflexivity.
Qed.
Lemma read d st : observed d st -> word st 199098=word st (bank (PtwDrob.robno st O)).
Proof.
 intros H.
 destruct (good_tap _ _ H 7 addr ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate)) as [Q D].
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
 pose proof (compute _ _ H 199098 1 218 498 _ _ drive R) as B.
 change (word st 199098=word st (bank q)).
 refine (eq_trans _ (eq_trans (part _ q ltac:(lia) V) F)).
 unfold word at 1. rewrite (WbBase.observed_pin _ _ 199098 _ _ B). reflexivity.
Qed.
Definition epoch:=t (L 57950 217 42) 147 26.
Lemma same init env s j : DutTrace.legal init env s j ->
 let st:=fst (s j) in word st (bank (PtwDrob.robno st O))=bitSlice (word st (Dest.row O)) 26 27 ->
 PtwDrobRead.same st O=true.
Proof.
 intros L st D. destruct (ExLoadMux.frame _ _ _ _ L) as [d [H U]]. fold st in H.
 pose proof (PtwHit.equal d st H 199106 225 4 1 (node 199098) (tap_expr 1 epoch) _ _
   ltac:(vm_compute;reflexivity) (PhysicalPc.get _ _ H 199098 1 218 498 ltac:(vm_compute;auto))
   (good_tap _ _ H 1 epoch ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate))) as R.
 change (word st (bank (PtwDrob.robno st O))=pick st 1 epoch) in D.
 rewrite (read _ _ H),D,Z.eqb_refl in R.
 pose proof (tap_bit _ _ H 199106 225 4 ltac:(vm_compute;auto)) as T.
 change (flag st 199106=true). destruct (flag st 199106);[reflexivity|].
 unfold PhysicalGuard.read in R,T. rewrite R in T. discriminate.
Qed.
End PipelineDrobRead.
