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
Module PipelineLoadWakeSet.
Import NativeStore Bus ReadZero CsrPathIqLimitProd NpcBankCheck LoadLogic PipelineLoadWakeSetPins.
Definition ew:=PipelineLoadWakePins.ew.
Lemma root:forallb (fun i=>let q:=Z.of_nat i in ew q=?id (pin q 0%nat 0%nat)) (seq 0 64)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque pin.
Section Logic.
Variables d st:State.
Hypotheses (H:observed d st) (U:routed d st).
Lemma leaf a b c x : atwidth c 1 -> atwidth x 32 ->
 drives a 1 (VExprCond (op c) (RV.lit 1 1) (RV.lit 1 0)) ->
 drives b 33 (VExprCond (op c) (join 33 32 (RV.lit 1 1) (op x)) (RV.lit 33 0)) ->
 Z.testbit (word st (id a)) 0=Z.testbit (word st (id b)) 32.
Proof.
 intros C X A B. pose proof (tap_bit _ _ H _ _ _ C) as T.
 assert (O:Select.good d st 1 (RV.lit 1 1) 1) by (split;[lia|reflexivity]).
 pose proof (PipelineFillPending.cat d st _ (op x) 1 32 _ _ ltac:(lia) ltac:(lia) O
    (PhysicalPc.get _ _ H _ _ _ _ X)) as M.
 rewrite (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ 1 0 ltac:(lia) A T O ltac:(split;[lia|reflexivity])),
   (ExLoadResponse.conditional _ _ H _ 33 _ _ _ _ _ 0 ltac:(lia) B T M ltac:(split;[lia|reflexivity])).
 destruct (flag st (id c));[rewrite above by lia|];reflexivity.
Qed.
Lemma inner a b c x y z u v : atwidth c 1 -> atwidth x 1 -> atwidth y 1 -> atwidth z 1 ->
 atwidth u 2 -> atwidth v 33 ->
 drives a 3 (VExprCond (op c) (join 3 2 (op x) (join 2 1 (op y) (op z))) (RV.lit 3 0)) ->
 drives b 35 (VExprCond (op c) (join 35 33 (op u) (op v)) (RV.lit 35 0)) ->
 (PhysicalGuard.read d st (id c) true -> Z.testbit (word st (id y)) 0=Z.testbit (word st (id v)) 32) ->
 Z.testbit (word st (id a)) 1=Z.testbit (word st (id b)) 32.
Proof.
 intros C X Y Z W V A B J. pose proof (tap_bit _ _ H _ _ _ C) as T.
 pose proof (PipelineFillPending.cat d st (op y) (op z) 1 1 _ _ ltac:(lia) ltac:(lia)
    (PhysicalPc.get _ _ H _ _ _ _ Y) (PhysicalPc.get _ _ H _ _ _ _ Z)) as M.
 pose proof (PipelineFillPending.cat d st (op x) _ 1 2 _ _ ltac:(lia) ltac:(lia)
    (PhysicalPc.get _ _ H _ _ _ _ X) M) as L.
 pose proof (PipelineFillPending.cat d st (op u) (op v) 2 33 _ _ ltac:(lia) ltac:(lia)
    (PhysicalPc.get _ _ H _ _ _ _ W) (PhysicalPc.get _ _ H _ _ _ _ V)) as K.
 rewrite (ExLoadResponse.conditional _ _ H _ 3 _ _ _ _ _ 0 ltac:(lia) A T L ltac:(split;[lia|reflexivity])),
   (ExLoadResponse.conditional _ _ H _ 35 _ _ _ _ _ 0 ltac:(lia) B T K ltac:(split;[lia|reflexivity])).
 destruct (flag st (id c));[rewrite (below _ _ _ _ 1), (above _ _ _ _ 1), (below _ _ _ _ 32) by lia;exact (J T)|reflexivity].
Qed.
Lemma paired a b c g u v x y z w :
 atwidth c 1 -> atwidth g 1 -> atwidth x 3 -> atwidth y 35 -> atwidth z 1 -> atwidth w 33 ->
 fast u=true -> fast v=true ->
 drives a 1 (pm c g u (tap_expr 1 (t x 3 1)) (op z) 1) ->
 drives b 33 (pm c g v (tap_expr 33 (t y 35 0)) (op w) 33) ->
 (flag st (id c)=true -> flag st (id g)=false) ->
 (PhysicalGuard.read d st (id c) true -> Z.testbit (word st (id x)) 1=Z.testbit (word st (id y)) 32) ->
 (PhysicalGuard.read d st (id g) true -> Z.testbit (word st (id z)) 0=Z.testbit (word st (id w)) 32) ->
 Z.testbit (word st (id a)) 0=Z.testbit (word st (id b)) 32.
Proof.
 intros C G X Y Z W I J A B N L R.
 pose proof (tap_bit _ _ H _ _ _ C) as P. pose proof (tap_bit _ _ H _ _ _ G) as Q.
 rewrite (PipelineLoadWakePmux.choose _ _ H U _ _ _ _ _ _ 1 _ _ _ _ ltac:(lia) A I P Q
    (good_tap _ _ H 1 (t x 3 1) ltac:(lia) ltac:(split;[exact X|cbn [t offset size];lia]))
    (PhysicalPc.get _ _ H _ _ _ _ Z) N),
   (PipelineLoadWakePmux.choose _ _ H U _ _ _ _ _ _ 33 _ _ _ _ ltac:(lia) B J P Q
    (good_tap _ _ H 33 (t y 35 0) ltac:(lia) ltac:(split;[exact Y|cbn [t offset size];lia]))
    (PhysicalPc.get _ _ H _ _ _ _ W) N).
 destruct (flag st (id c));[|destruct (flag st (id g));[exact (R Q)|reflexivity]].
 cbn [pick t offset key]. unfold bitSlice. rewrite !Z.land_spec,!Z.shiftr_spec by lia.
 rewrite !andb_true_r. exact (L P).
Qed.

Definition sync l:=atwidth l 43 /\ Z.testbit (word st (id l)) 41=Z.testbit (word st (id l)) 32.
Lemma join_stage (p:nat->link) n next: atwidth (p 1%nat) 1 ->
 drives (p 0%nat) 43 (cond p n next) ->
 (exists x, Select.good d st 43 (payload p) x /\ Z.testbit x 41=Z.testbit x 32) ->
 (n<>4%nat -> sync next) -> sync (p 0%nat).
Proof.
 intros C D [x [V T]] Y. split;[exact (width_of _ _ _ D)|].
 pose proof (tap_bit _ _ H _ _ _ C) as B.
 unfold cond in D. destruct (Nat.eqb_spec n 0) as [->|N].
 - destruct (Y ltac:(lia)) as [W S].
   rewrite (ExLoadResponse.conditional _ _ H _ 43 _ _ _ _ _ _ ltac:(lia) D B (PhysicalPc.get _ _ H _ _ _ _ W) V).
   destruct (flag st (id (p 1%nat)));assumption.
 - destruct (Nat.eqb_spec n 4) as [->|K].
   + rewrite (ExLoadResponse.conditional _ _ H _ 43 _ _ _ _ _ 0 ltac:(lia) D B V ltac:(split;[lia|reflexivity])).
     destruct (flag st (id (p 1%nat)));[exact T|reflexivity].
   + destruct (Y K) as [W S].
     rewrite (ExLoadResponse.conditional _ _ H _ 43 _ _ _ _ _ _ ltac:(lia) D B V (PhysicalPc.get _ _ H _ _ _ _ W)).
     destruct (flag st (id (p 1%nat)));assumption.
Qed.
Lemma layer p n next: check (ResultCheck.cache mask) fast p n next=true ->
 (n<>4%nat -> sync next) -> sync (p 0%nat).
Proof.
 intros V K. unfold check in V.
 destruct (andb_prop _ _ V) as [Vx D0]. clear V. rename Vx into V.
 destruct (andb_prop _ _ V) as [Vx D7]. clear V. rename Vx into V.
 destruct (andb_prop _ _ V) as [Vx D3]. clear V. rename Vx into V.
 destruct (andb_prop _ _ V) as [Vx D19]. clear V. rename Vx into V.
 destruct (andb_prop _ _ V) as [Vx D17]. clear V. rename Vx into V.
 destruct (andb_prop _ _ V) as [Vx D23]. clear V. rename Vx into V.
 destruct (andb_prop _ _ V) as [Vx D21]. clear V. rename Vx into V.
 destruct (andb_prop _ _ V) as [Vx D40]. clear V. rename Vx into V.
 destruct (andb_prop _ _ V) as [Vx D39]. clear V. rename Vx into V.
 destruct (andb_prop _ _ V) as [Vx D34]. clear V. rename Vx into V.
 destruct (andb_prop _ _ V) as [Vx D33]. clear V. rename Vx into V.
 destruct (andb_prop _ _ V) as [Vx D30]. clear V. rename Vx into V.
 destruct (andb_prop _ _ V) as [Vx D27]. clear V. rename Vx into V.
 destruct (andb_prop _ _ V) as [Vx D16]. clear V. rename Vx into V.
 destruct (andb_prop _ _ V) as [Vx D15]. clear V. rename Vx into V.
 destruct (andb_prop _ _ V) as [Vx D14]. clear V. rename Vx into V.
 destruct (andb_prop _ _ V) as [Vx D13]. clear V. rename Vx into V.
 destruct (andb_prop _ _ V) as [Vx I42]. clear V. rename Vx into V.
 destruct (andb_prop _ _ V) as [Vx I41]. clear V. rename Vx into V.
 destruct (andb_prop _ _ V) as [Vx I32]. clear V. rename Vx into V.
 destruct (andb_prop _ _ V) as [Vx I31]. clear V. rename Vx into V.
 destruct (andb_prop _ _ V) as [Vx I24]. clear V. rename Vx into V.
 destruct (andb_prop _ _ V) as [Vx I22]. clear V. rename Vx into V.
 destruct (andb_prop _ _ V) as [Vx I20]. clear V. rename Vx into V.
 destruct (andb_prop _ _ V) as [Vx I18]. clear V. rename Vx into V.
 destruct (andb_prop _ _ V) as [Vx I12]. clear V. rename Vx into V.
 destruct (andb_prop _ _ V) as [Vx I11]. clear V. rename Vx into V.
 destruct (andb_prop _ _ V) as [Vx D9]. clear V. rename Vx into V.
 destruct (andb_prop _ _ V) as [Vx D8]. clear V. rename Vx into V.
 destruct (andb_prop _ _ V) as [Vx W10]. clear V. rename Vx into V.
 destruct (andb_prop _ _ V) as [Vx W38]. clear V. rename Vx into V.
 destruct (andb_prop _ _ V) as [Vx W37]. clear V. rename Vx into V.
 destruct (andb_prop _ _ V) as [Vx W36]. clear V. rename Vx into V.
 destruct (andb_prop _ _ V) as [Vx W35]. clear V. rename Vx into V.
 destruct (andb_prop _ _ V) as [Vx W29]. clear V. rename Vx into V.
 destruct (andb_prop _ _ V) as [Vx W28]. clear V. rename Vx into V.
 destruct (andb_prop _ _ V) as [Vx W26]. clear V. rename Vx into V.
 destruct (andb_prop _ _ V) as [Vx W25]. clear V. rename Vx into V.
 destruct (andb_prop _ _ V) as [Vx W6]. clear V. rename Vx into V.
 destruct (andb_prop _ _ V) as [Vx W5]. clear V. rename Vx into V.
 destruct (andb_prop _ _ V) as [Vx W4]. clear V. rename Vx into V.
 destruct (andb_prop _ _ V) as [Vx W2]. clear V. rename Vx into V.
 rename V into W1.
 apply width_ok in W1.
 apply width_ok in W2.
 apply width_ok in W4.
 apply width_ok in W5.
 apply width_ok in W6.
 apply width_ok in W25.
 apply width_ok in W26.
 apply width_ok in W28.
 apply width_ok in W29.
 apply width_ok in W35.
 apply width_ok in W36.
 apply width_ok in W37.
 apply width_ok in W38.
 apply width_ok in W10.
 apply drive_ok in D8.
 apply drive_ok in D9.
 apply drive_ok in D13.
 apply drive_ok in D14.
 apply drive_ok in D15.
 apply drive_ok in D16.
 apply drive_ok in D27.
 apply drive_ok in D30.
 apply drive_ok in D33.
 apply drive_ok in D34.
 apply drive_ok in D39.
 apply drive_ok in D40.
 apply drive_ok in D21.
 apply drive_ok in D23.
 apply drive_ok in D17.
 apply drive_ok in D19.
 apply drive_ok in D3.
 apply drive_ok in D7.
 apply drive_ok in D0.

 refine (join_stage _ _ _ W1 D0 _ K).
 apply (PipelineLoadWakePack.pack _ _ H p W2 (width_of _ _ _ D3) W4 W5 W6 (width_of _ _ _ D7)).
 apply (paired _ _ _ _ _ _ _ _ _ _ (width_of _ _ _ D8) (width_of _ _ _ D9)
    (width_of _ _ _ D13) (width_of _ _ _ D14) (width_of _ _ _ D15) (width_of _ _ _ D16) I11 I12 D3 D7).
 - assert (V:exists x, Select.good d st 3 (cause p n) x).
   { unfold cause. destruct (Nat.eqb n 0).
     - eexists. exact (PhysicalPc.get _ _ H _ _ _ _ W10).
     - eexists. exact (good_tap _ _ H 3 (t (p 10%nat) 12 6) ltac:(lia) ltac:(split;[exact W10|cbn [t offset size];lia])). }
   destruct V as [x X].
   rewrite (ReadRoute.bit_value _ _ _ _ (PtwHit.equal _ _ H _ _ _ 3 _ _ _ 1 D8 X ltac:(split;[lia|reflexivity]))),
    (ReadRoute.bit_value _ _ _ _ (PtwHit.equal _ _ H _ _ _ 3 _ _ _ 3 D9 X ltac:(split;[lia|reflexivity]))).
   rewrite Z.eqb_eq,Z.eqb_neq. lia.
 - intro A.
   rewrite (PipelineLoadFallback.pass _ _ H U _ 3 _ _ _ ltac:(lia) I18 D13 (width_of _ _ _ D17) A),
     (PipelineLoadFallback.pass _ _ H U _ 35 _ _ _ ltac:(lia) I20 D14 (width_of _ _ _ D19) A).
   apply (inner _ _ _ _ _ _ _ _ W25 W26 (width_of _ _ _ D27) W28 W29 (width_of _ _ _ D30) D17 D19).
   intro B.
   rewrite (PipelineLoadFallback.pass _ _ H U _ 1 _ _ _ ltac:(lia) I31 D27 (width_of _ _ _ D33) A),
     (PipelineLoadFallback.pass _ _ H U _ 33 _ _ _ ltac:(lia) I32 D30 (width_of _ _ _ D34) A),
     (PipelineLoadFallback.pass _ _ H U _ 1 _ _ _ ltac:(lia) I41 D33 (width_of _ _ _ D39) B),
     (PipelineLoadFallback.pass _ _ H U _ 33 _ _ _ ltac:(lia) I42 D34 (width_of _ _ _ D40) B).
   exact (leaf _ _ _ _ W35 W36 D39 D40).
 - intro B.
   rewrite (PipelineLoadFallback.pass _ _ H U _ 1 _ _ _ ltac:(lia) I22 D15 (width_of _ _ _ D21) B),
     (PipelineLoadFallback.pass _ _ H U _ 33 _ _ _ ltac:(lia) I24 D16 (width_of _ _ _ D23) B).
   exact (leaf _ _ _ _ W37 W38 D21 D23).
Qed.
Lemma wired q:0<=q<64 -> sync (pin q 0%nat 0%nat).
Proof.
 intro Q. 
 apply (layer _ _ _ (verified q 0%nat Q ltac:(lia))). intro.
 apply (layer _ _ _ (verified q 1%nat Q ltac:(lia))). intro.
 apply (layer _ _ _ (verified q 2%nat Q ltac:(lia))). intro.
 apply (layer _ _ _ (verified q 3%nat Q ltac:(lia))). intro.
 apply (layer _ _ _ (verified q 4%nat Q ltac:(lia))). intro. lia.
Qed.
End Logic.
Theorem res d st q:observed d st -> routed d st -> 0<=q<64 ->
 Z.testbit (word st (ew q)) 41=true -> Z.testbit (word st (ew q)) 32=true.
Proof.
 intros H U Q.
 pose proof (proj1 (forallb_forall _ _) root (Z.to_nat q) ltac:(apply in_seq;lia)) as R.
 cbv beta zeta in R. rewrite Z2Nat.id,Z.eqb_eq in R by lia.
 now rewrite R,(proj2 (wired _ _ H U _ Q)).
Qed.
End PipelineLoadWakeSet.
