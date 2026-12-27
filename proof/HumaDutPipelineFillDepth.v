From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative HumaDutGuard.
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

From Huma Require Import HumaDutExLoadMux.
Import ExLoadMux.

From Huma Require Import HumaDutPipelineFillQueue.
Import PipelineFillQueue.
Module PipelineFillDepth.
Section Read.
Variables d st:State.
Hypothesis H:observed d st.
Lemma extend_bit k b:PhysicalGuard.read d st (id k) b -> Select.good d st 4 (extend k) (Z.b2z b).
Proof.
 intro T. split;[destruct b;cbn [Z.b2z];lia|].
 pose proof (join_value d st 3 1 (RV.lit 3 0) (op k) 0 (Z.b2z b) ltac:(lia) ltac:(lia) eq_refl T) as X.
 destruct b;exact X.
Qed.
Lemma sub k a b x y:drives k 4 (VExprBinOp VBinSub a b) ->
 Select.good d st 4 a x -> Select.good d st 4 b y -> word st (id k)=(x-y) mod 16.
Proof.
 intros T [X A] [Y B]. apply (ExLoadMux.write _ _ H _ _ _ (width_of _ _ _ T)).
 apply (Frame.compute _ _ H _ _ _ _ _ _ T).
 unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in A,B. rewrite A,B.
 change (value 4 (Z.land (((x mod 2^4-y mod 2^4) mod 2^4) mod 2^4) (Z.ones 4))=value 4 ((x-y) mod 2^4)).
 rewrite Z.land_ones,!Z.mod_mod,(Z.mod_small _ _ X),(Z.mod_small _ _ Y) by lia. reflexivity.
Qed.
Lemma remain_exact:0<=cnt st<=8 -> word st 191936=left st /\ 0<=left st<=8.
Proof.
 intros C. destruct PipelineFillQueue.layout as (D&R&A&B&S0&_).
 pose proof (PhysicalPc.get _ _ H _ _ _ _ D) as K.
 assert (Y:PhysicalGuard.read d st (id any) (negb (cnt st=?0))).
 { apply (Frame.compute _ _ H _ _ _ _ _ _ A).
   destruct K as [X V]. unfold ev,RV.resize,RV.cast,op,node. cbn [evalExpr sfbits]. unfold ev,rd in V. rewrite V.
   change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z (negb (cnt st mod 2^4=?0)))))=value 1 (Z.b2z (negb (cnt st=?0)))).
   rewrite (Z.mod_small (cnt st) (2^4) ltac:(lia)). destruct (cnt st=?0);reflexivity. }
 pose proof (logical _ _ H _ _ _ _ _ B (tap_bit _ _ H _ _ _ R) Y) as P.
 pose proof (sub _ _ _ _ _ S0 K (extend_bit _ _ P)) as Z0.
 change (word st 191936=left st mod 16) in Z0.
 assert (T:0<=left st<=8).
 { unfold left. destruct (response st);cbn [andb];[destruct (cnt st=?0) eqn:E;[apply Z.eqb_eq in E|apply Z.eqb_neq in E]|];cbn [negb Z.b2z];lia. }
 rewrite Z0,Z.mod_small by lia. auto.
Qed.
Lemma space:0<=cnt st<=8 -> word st 191938=8-left st.
Proof.
 intro C. destruct PipelineFillQueue.layout as (_&_&_&_&S0&F&_).
 destruct (remain_exact C) as [A B].
 pose proof (sub _ _ _ 8 _ F ltac:(split;[lia|reflexivity]) (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ S0))) as P.
 change (word st 191938=(8-word st 191936) mod 16) in P. rewrite A,Z.mod_small in P by lia. exact P.
Qed.
Lemma update:0<=cnt st<=8 -> 0<=word st 192242<=8.
Proof.
 intro C. destruct PipelineFillQueue.layout as (_&_&_&_&S0&_&G&P&A&U&_).
 destruct (remain_exact C) as [R B].
 destruct (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ S0)) as [T V].
 change (0<=word st 191936<2^4) in T.
 assert (X:PhysicalGuard.read d st (id guard) (word st 191936 <? 8)).
 { apply (Frame.compute _ _ H _ _ _ _ _ _ G).
   unfold ev,RV.resize,RV.cast,op,node. cbn [evalExpr sfbits]. unfold ev,rd in V. rewrite V.
   change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z (word st 191936 mod 2^4 <? 8))))=value 1 (Z.b2z (word st 191936 <? 8))).
   rewrite (Z.mod_small _ _ T). destruct (word st 191936 <? 8);reflexivity. }
 pose proof (logical _ _ H _ _ _ _ _ A (tap_bit _ _ H _ _ _ P) X) as D.
 destruct (extend_bit _ _ D) as [M Y].
 set (b:=Z.b2z (flag st (id push) && (word st 191936 <? 8))) in *.
 assert (L:0<=word st 191936+b<=8).
 { unfold b. destruct (word st 191936 <? 8) eqn:E;[apply Z.ltb_lt in E|apply Z.ltb_ge in E];
   destruct (flag st (id push));cbn [andb Z.b2z];lia. }
 assert (W:word st 192242=word st 191936+b).
 { apply (ExLoadMux.write _ _ H _ _ _ (width_of _ _ _ U)). apply (Frame.compute _ _ H _ _ _ _ _ _ U).
   unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in V,Y. rewrite Y. unfold op,node. cbn [evalExpr sfbits]. unfold rd in V. rewrite V.
   change (value 4 (Z.land (((word st 191936 mod 2^4+b mod 2^4) mod 2^4) mod 2^4) (Z.ones 4))=value 4 (word st 191936+b)).
   rewrite Z.land_ones,!Z.mod_mod,(Z.mod_small _ _ T),(Z.mod_small _ _ M),Z.mod_small by lia. reflexivity. }
 now rewrite W.
Qed.
End Read.
End PipelineFillDepth.
