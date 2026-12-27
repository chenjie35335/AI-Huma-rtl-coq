From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import Frame.
From Huma Require Import HumaDutStore HumaDutBus HumaDutReadZero HumaDutSelect
 HumaDutPc HumaDutPipelineFillPending HumaDutCsrPathIqLimitProd.
From Huma Require Import HumaDutPipelineLoadWakePack HumaDutPipelineLoadWakeSetPins
 HumaDutPipelineLoadWakePmux HumaDutPipelineLoadWakePins HumaDutPipelineLoadFallback
 HumaDutReadRoute HumaDutExLoadResponse HumaDutNpcBankCheck HumaDutLoadCore HumaDutPtwNextHit HumaDutGuard HumaDutResultCheck.
Module PipelineLoadHeldLeaf.
Import NativeStore Bus ReadZero CsrPathIqLimitProd NpcBankCheck LoadLogic PipelineLoadWakeSetPins.
Definition delivers x z:=Z.testbit x 32=true -> bitSlice x 0 32=z.
Lemma low x y:(forall i,0<=i<32 -> Z.testbit x i=Z.testbit y i) -> bitSlice x 0 32=bitSlice y 0 32.
Proof.
 intro F. apply Z.bits_inj. intro i. unfold bitSlice. rewrite !Z.shiftr_0_r,!Z.land_spec.
 destruct (Z_lt_ge_dec i 0);[now rewrite !Z.testbit_neg_r by lia|].
 destruct (Z_lt_ge_dec i 32);[now rewrite F by lia|].
 change (Z.lnot (Z.shiftl (-1) (32-0))) with (Z.ones 32). now rewrite Z.ones_spec_high,!andb_false_r by lia.
Qed.
Lemma transfer x y z:(forall i,0<=i<=32 -> Z.testbit x i=Z.testbit y i) -> delivers y z -> delivers x z.
Proof. intros F Y T. rewrite (low x y ltac:(intros;apply F;lia)). apply Y. now rewrite <-F by lia. Qed.
Lemma lit z:delivers 0 z.
Proof. intro X. discriminate. Qed.
Section Logic.
Variables d st:State.
Hypotheses (H:observed d st) .
Lemma leaf b c x z:atwidth c 1 -> atwidth x 32 ->
 drives b 33 (VExprCond (op c) (join 33 32 (RV.lit 1 1) (op x)) (RV.lit 33 0)) ->
 (flag st (id c)=true -> word st (id x)=z) -> delivers (word st (id b)) z.
Proof.
 intros C X B E. pose proof (tap_bit _ _ H _ _ _ C) as T.
 assert (O:Select.good d st 1 (RV.lit 1 1) 1) by (split;[lia|reflexivity]).
 pose proof (PipelineFillPending.cat d st _ (op x) 1 32 _ _ ltac:(lia) ltac:(lia) O
    (PhysicalPc.get _ _ H _ _ _ _ X)) as M.
 rewrite (ExLoadResponse.conditional _ _ H _ 33 _ _ _ _ _ 0 ltac:(lia) B T M ltac:(split;[lia|reflexivity])).
 destruct (flag st (id c));[|apply lit]. intro D.
 rewrite (low (parts 1 (word st (id x)) 1 32) (word st (id x)) ltac:(intros;rewrite below by lia; reflexivity)).
 rewrite bitSlice_alt by lia. unfold bitSlice'. rewrite Z.div_1_r. change (word st (id x) mod 2^32=z).
 now rewrite (Z.mod_small _ _ (proj1 (PhysicalPc.get _ _ H _ _ _ _ X))),E.
Qed.
Lemma pack (p:nat->link):
 atwidth (p 2%nat) 1 -> atwidth (p 3%nat) 1 -> atwidth (p 4%nat) 1 ->
 atwidth (p 5%nat) 3 -> atwidth (p 6%nat) 2 -> atwidth (p 7%nat) 33 ->
 
 exists x,Select.good d st 43 (PipelineLoadWakePack.payload p) x /\ (forall z,delivers (word st (id (p 7%nat))) z -> delivers x z).
Proof.
 intros A B C D E F.
 assert (Z0:Select.good d st 1 (RV.lit 1 0) 0) by (split;[lia|reflexivity]).
 pose proof (PipelineFillPending.cat d st (op (p 2%nat)) (op (p 3%nat)) 1 1 _ _ ltac:(lia) ltac:(lia)
   (PhysicalPc.get _ _ H _ _ _ _ A) (PhysicalPc.get _ _ H _ _ _ _ B)) as U.
 pose proof (PipelineFillPending.cat d st (op (p 4%nat)) _ 1 1 _ _ ltac:(lia) ltac:(lia)
   (PhysicalPc.get _ _ H _ _ _ _ C) Z0) as V.
 pose proof (PipelineFillPending.cat d st (op (p 5%nat)) _ 3 1 _ _ ltac:(lia) ltac:(lia)
   (PhysicalPc.get _ _ H _ _ _ _ D) Z0) as W.
 pose proof (PipelineFillPending.cat d st (op (p 6%nat)) (op (p 7%nat)) 2 33 _ _ ltac:(lia) ltac:(lia)
   (PhysicalPc.get _ _ H _ _ _ _ E) (PhysicalPc.get _ _ H _ _ _ _ F)) as X.
 pose proof (PipelineFillPending.cat d st _ _ 2 2 _ _ ltac:(lia) ltac:(lia) U V) as Y.
 pose proof (PipelineFillPending.cat d st _ _ 4 35 _ _ ltac:(lia) ltac:(lia) W X) as K.
 eexists. split;[exact (PipelineFillPending.cat d st _ _ 4 39 _ _ ltac:(lia) ltac:(lia) Y K)|].
 intros z D0. refine (transfer _ _ _ _ D0). intros i I. now rewrite !(below _ _ _ _ i) by lia.
Qed.
End Logic.
End PipelineLoadHeldLeaf.
