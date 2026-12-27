From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus.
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

From Huma Require Import HumaDutExLoadMux.
Import ExLoadMux.
From Huma Require Import HumaDutExLoadBits HumaDutExLoadResponse.

From Huma Require Import HumaDutPipelineRetryPins.

Import PipelineRetryPins.
From Huma Require Import HumaDutRobFlags.

From Huma Require Import HumaDutPipelineRetryCause.

From Huma Require Import HumaDutStqWrite.

From Huma Require Import HumaDutPipelineFillPending.
Import PipelineFillPending.
From Huma Require Import HumaDutPipelineFillDispatch.
Import PipelineFillDispatch.
From Huma Require Import HumaDutPipelineFillFlow.
Import PipelineFillFlow.
From Huma Require Import HumaDutPipelineFillStageBus.
Import PipelineFillStageBus.
From Huma Require Import HumaDutPipelineFillPost.
Import PipelineFillPost.
Module PipelineFillPre.
Definition pick1:=p 194558 456 33.
Definition pickn:=p 194572 457 944.
Definition wide:=p 194576 466 662.
Definition packet:=p 194571 466 661.
Definition pop:=p 194537 448 210.
Definition clear:=p 194600 472 876.
Definition any:=p 194601 483 885.
Definition raw:=join 625 622 (RV.lit 3 6) (join 622 621 (op pick1) (tap_expr 621 (t packet 622 0))).
Lemma pins:
 atwidth pick1 1 /\ drives pickn 2 (ExLoadBits.invert (RV.resize 2 (join 2 1 (RV.lit 1 0) (op pick1)))) /\
 atwidth wide 622 /\ drives removed 1244 (VExprBinOp VBinShl (RV.cast 1244 (op wide))
  (VExprBinOp VBinMul (tap_expr 1 (t pickn 2 0)) (RV.num 622))) /\
 proper 621 (t packet 622 0) /\ atwidth pop 625 /\
 drives prebus 625 (VExprCond (op preempt) raw (op pop)) /\
 drives clear 1 (VExprUniOp VUniNot (tap_expr 1 (t prebus 625 624))) /\
 proper 1 (t prebus 625 624) /\
 atwidth any 1 /\ drives dispatch 1 (la (op clear) (op any)).
Proof. vm_compute;repeat constructor;discriminate. Qed.
Section View.
Variables d st:State.
Hypothesis H:observed d st.
Lemma select:stolen st=true -> flag st (id pick1)=false.
Proof.
 intro X. apply andb_true_iff in X as [_ X].
 destruct pins as (P&G&Y&D&_).
 destruct (flag st (id pick1)) eqn:K;[|reflexivity].
 pose proof (tap_bit _ _ H _ _ _ P) as A. rewrite K in A.
 assert (T:rd d st (id pickn)=value 2 2).
 { apply (Frame.compute _ _ H _ _ _ _ _ _ G).
   unfold ev,RV.resize,RV.cast,ExLoadBits.invert,join,op,node. cbn [evalExpr sfbits].
   unfold PhysicalGuard.read in A. rewrite A. reflexivity. }
 destruct (PhysicalPc.get _ _ H _ _ _ _ Y) as [R V].
 assert (U:word st (id removed)=word st (id wide)).
 { apply (ExLoadMux.write _ _ H _ _ _ (width_of _ _ _ D)).
   apply (Frame.compute _ _ H _ _ _ _ _ _ D). apply Pack.resize_same;[lia|split;lia|].
   unfold ev,RV.cast,op,tap_expr,t,ReadZero.t,node,offset,key. cbn [evalExpr sfbits].
   unfold rd in T,V. cbn [Bus.key]. rewrite T,V.
   change (value 1244 (Z.shiftl ((word st (id wide) mod 2^622) mod 2^1244) 0)=value 1244 (word st (id wide))).
   rewrite Z.shiftl_0_r,(Z.mod_small _ _ R),Z.mod_small by lia. reflexivity. }
 change (Z.testbit (word st (id removed)) 1243=true) in X. rewrite U in X.
 assert (Z0:Z.testbit (word st (id wide)) 1243=false).
 { rewrite <-(Z.mod_small _ _ R). apply Z.mod_pow2_bits_high;lia. }
 rewrite Z0 in X. discriminate X.
Qed.
Lemma launch:stolen st=true -> exists b,word st (id value_d)=parts 12 b 4 621.
Proof.
 intro T. pose proof (select T) as K. apply andb_true_iff in T as [D _].
 change (flag st (id preempt)=true) in D.
 destruct PipelineFillDispatch.pins as (_&V&_).
 destruct pins as (P&_&_&_&I&W&A&B&C&Y&G).
 assert (L:Select.good d st 3 (RV.lit 3 6) 6) by (split;[lia|reflexivity]).
 assert (J:Select.good d st 1 (op pick1) 0).
 { split;[lia|]. pose proof (tap_bit _ _ H _ _ _ P) as U. rewrite K in U. exact U. }
 pose proof (cat d st _ _ 1 621 _ _ ltac:(lia) ltac:(lia) J (Bus.good_tap _ _ H 621 _ ltac:(lia) I)) as F.
 pose proof (cat d st _ _ 3 622 _ _ ltac:(lia) ltac:(lia) L F) as E.
 pose proof (ExLoadResponse.conditional _ _ H _ 625 _ _ _ _ _ _ ltac:(lia) A
    (tap_bit _ _ H _ _ _ V) E (PhysicalPc.get _ _ H _ _ _ _ W)) as Q.
 rewrite D in Q.
 set (b:=pick st 621 (t packet 622 0)) in *.
 assert (Z0:parts 6 (parts 0 b 1 621) 3 622=parts 12 b 4 621).
 { unfold parts. change (Z.shiftl (0 mod 2^1) 621) with 0. rewrite Z.lor_0_l.
   rewrite (Z.mod_small (b mod 2^621) (2^622)).
   - reflexivity.
   - pose proof (Z.mod_pos_bound b (2^621) ltac:(lia));lia. }
 rewrite Z0 in Q.
 assert (Top:(pick st 1 (t prebus 625 624)=?1)=true).
 { change (StqWrite.cut (word st (id prebus)) 624 1=?1=true).
   rewrite Q,StqWrite.cut_split by lia. reflexivity. }
 pose proof (logical _ _ H _ _ _ _ _ G
   (PipelineRetryCause.invert _ _ H _ _ _ B (RobFlags.bit_at _ _ H _ C))
   (tap_bit _ _ H _ _ _ Y)) as R.
 rewrite Top in R.
 rewrite (PipelineFillPost.bus _ _ H),(ReadRoute.bit_value _ _ _ _ R).
 exists b;exact Q.
Qed.
End View.
End PipelineFillPre.
