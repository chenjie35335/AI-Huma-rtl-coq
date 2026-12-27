From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
Import ReadZero.

From Huma Require Import HumaDutGprPositiveMask.

From Huma Require Import HumaDutLoadCore.
Import LoadLogic ReadZero.
From Huma Require Import HumaDutBus.
Import Bus.
From Huma Require Import HumaDutStore.
Import NativeStore.

From Huma Require Import HumaDutSelect.

From Huma Require Import HumaDutArb HumaDutRobDoneTally HumaDutRobDoneEnqueue HumaDutPc HumaDutPack
 HumaDutStqFastTypeQBWakeBroadcast.
Import ReadZero Bus LoadLogic.

From Huma Require Import HumaNative HumaDutGuard HumaDutStqFastTypeQBWakeWires
 HumaDutStqFastTypeQBWakeBusRank HumaDutExMulMask.
Module StqFastTypeQBWakeMux.
Import StqFastTypeQBWakeWires StqFastTypeQBWakeBusRank Select.
Section Facts.
Variables d st:State.
Hypothesis H:observed d st.
Lemma masked j i : (i<18)%nat -> (j<4)%nat ->
 good d st 7 (op (mask j i)) (if flag st (id (gate j i)) then word st (id (addr i)) else 0).
Proof.
 intros I J. destruct (circuit _ I) as [_ [_ [_ [_ M]]]]. destruct (M j J) as [_ [D [B _]]].
 destruct (channel _ I) as [In [P _]].
 pose proof (proj1 (proj2 (proj1 (Forall_forall _ _) Arb.checked _ In))) as W.
 rewrite P in W. destruct (PhysicalPc.get _ _ H _ _ _ _ W) as [R X].
 pose proof (tap_bit _ _ H _ _ _ (width_of _ _ _ D)) as F.
 set (b:=flag st (id (gate j i))) in *.
 assert (Y:ev d st (GprPositiveMask.spread7 (op (gate j i)))=value 7 (if b then 2^7-1 else 0)).
 { unfold GprPositiveMask.spread7,op,node,join,ev,RV.cast. cbn [evalExpr sfbits].
   unfold PhysicalGuard.read in F. rewrite F. destruct b;reflexivity. }
 set (x:=word st (id (addr i))) in *.
 assert (T:0<=(if b then x else 0)<2^7) by (destruct b;lia).
 split;[exact T|]. apply (Frame.compute _ _ H _ _ _ _ _ _ B).
 apply Pack.resize_same;[lia|exact T|].
 change (ev d st (op (addr i))=value 7 x) in X.
 unfold ev. cbn [evalExpr]. fold (ev d st). rewrite X,Y.
 change (Sret (HMapBits (szBAnd (Build_SZ x 7 false)
    (Build_SZ (if b then 2^7-1 else 0) 7 false))) = value 7 (if b then x else 0)).
 destruct b.
 - rewrite (Pack.mask 7 _ ltac:(lia) R). reflexivity.
 - unfold szBAnd,szNorm,szNormZ. cbn [zof szof snof].
   rewrite Z.max_id,!Z.mod_0_l,Z.land_0_r by (apply Z.pow_nonzero;lia). reflexivity.
Qed.
Lemma second l a b x : drives l 7 (VExprBinOp VBinBOr (op a) (op b)) ->
 good d st 7 (op a) 0 -> good d st 7 (op b) x -> good d st 7 (op l) x.
Proof.
 intros T [_ P] [X Q]. split;[exact X|].
 apply (Frame.compute _ _ H _ _ _ _ _ _ T). apply Pack.resize_same;[lia|exact X|].
 unfold ev. cbn [evalExpr]. fold (ev d st). rewrite P,Q.
 change (Sret (HMapBits (szBOr (Build_SZ 0 7 false) (Build_SZ x 7 false))) = value 7 x).
 unfold szBOr,szNorm,szNormZ. cbn [zof szof snof].
 rewrite Z.max_id,!Z.mod_0_l,Z.lor_0_l,!Z.mod_mod,(Z.mod_small _ _ X)
    by (apply Z.pow_nonzero;lia). reflexivity.
Qed.
Lemma tags j n : (j<4)%nat -> (n<18)%nat ->
 exists x,good d st 7 (op (joinat j n)) x /\
 (x<>0 -> exists i,(i<=n)%nat /\ fired st i=true /\
  RobTally.tally (fired st) i=Z.of_nat j /\ word st (id (addr i))=x).
Proof.
 intros J N. induction n as [|n IH].
 - pose proof (masked j O N J) as D. eexists. split;[exact D|].
   destruct (flag st (id (gate j O))) eqn:F;[|congruence].
   intro. exists O. destruct (winner _ _ H j O N J F). auto.
 - destruct (IH ltac:(lia)) as [x [A U]].
   pose proof (masked j (S n) N J) as D.
   destruct (circuit _ N) as [_ [_ [_ [_ M]]]]. destruct (M j J) as [_ [_ [_ C]]].
   specialize (C n eq_refl).
   destruct (flag st (id (gate j (S n)))) eqn:F.
   + destruct (winner _ _ H j (S n) N J F) as [V B].
     assert (Z:x=0).
     { destruct (Z.eq_dec x 0);auto. destruct (U n0) as (i&I&R&T&_).
       pose proof (RobEnqueue.ordered _ i (S n) ltac:(lia) R). lia. }
     subst x. eexists. split;[exact (second _ _ _ _ C A D)|].
     intro. exists (S n);auto.
   + exists x. split;[exact (ExMulMask.merge _ _ H 7 _ _ _ _ ltac:(lia) C A D)|].
     intro NZ. destruct (U NZ) as [i [I M0]]. exists i. split;[lia|exact M0].
Qed.
Theorem written j v : (j<4)%nat -> v<>0 ->
 pick st 7 (StqFastTypeQBWakeBroadcast.tag (StqFastTypeQBWakeBroadcast.lane j))=v ->
 existsb (Arb.hit st v) Arb.ports=true.
Proof.
 intros J NZ Q.
 assert (P:word st (id (joinat j 17))=v) by (do 4 (destruct j;[exact Q|]);lia).
 destruct (tags j 17%nat J ltac:(lia)) as [x [[R E] U]].
 assert (K:word st (id (joinat j 17))=x).
 { unfold word. change (rd d st (id (joinat j 17))=value 7 x) in E. destruct (circuit 17%nat ltac:(lia)) as [_ [_ [_ [_ M]]]]. destruct (M j J) as [_ [_ [_ D]]].
   rewrite <- (proj1 (typed _ _ H _ _ _ _ (width_of _ _ _ (D 16%nat eq_refl)))), E. reflexivity. }
 rewrite <-P,K in NZ|-*. destruct (U NZ) as (i&I&F&_&W).
 destruct (channel i ltac:(lia)) as [In [B _]]. apply existsb_exists. exists (chan i).
 split;[exact In|]. unfold Arb.hit. rewrite (active _ _ H i ltac:(lia) F),B,W,!Z.eqb_refl. reflexivity.
Qed.
End Facts.
End StqFastTypeQBWakeMux.
