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
From Huma Require Import HumaDutPipelineLoadHeldLeaf.
Module PipelineLoadHeldStage.
Import NativeStore Bus ReadZero CsrPathIqLimitProd NpcBankCheck LoadLogic PipelineLoadWakeSetPins PipelineLoadHeldLeaf.
Section Logic.
Variables d st:State.
Hypotheses (H:observed d st) (U:routed d st).
Definition ready (p:nat->link) z:=
 (flag st (id (p 8%nat))=true -> flag st (id (p 25%nat))=true ->
 flag st (id (p 35%nat))=true -> word st (id (p 36%nat))=z) /\
 (flag st (id (p 8%nat))=false -> flag st (id (p 9%nat))=true ->
 flag st (id (p 37%nat))=true -> word st (id (p 38%nat))=z).
Lemma layer p n next z:check (ResultCheck.cache mask) fast p n next=true ->
 (n<>4%nat -> atwidth next 43) ->
 (flag st (id (p 1%nat))=negb (Nat.eqb n 0) -> ready p z) ->
 (n<>4%nat -> flag st (id (p 1%nat))=Nat.eqb n 0 -> delivers (word st (id next)) z) ->
 delivers (word st (id (p 0%nat))) z.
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
 intros Main Tail.
 destruct (pack d st H p W2 (width_of _ _ _ D3) W4 W5 W6 (width_of _ _ _ D7)) as [xx [Y YY]].
 assert (R:ready p z -> delivers xx z).
 { intros [Left Right]. apply YY.
 assert (N:flag st (id (p 8%nat))=true -> flag st (id (p 9%nat))=false).
 {
 assert (V:exists x, Select.good d st 3 (cause p n) x).
   { unfold cause. destruct (Nat.eqb n 0).
     - eexists. exact (PhysicalPc.get _ _ H _ _ _ _ W10).
     - eexists. exact (good_tap _ _ H 3 (t (p 10%nat) 12 6) ltac:(lia) ltac:(split;[exact W10|cbn [t offset size];lia])). }
   destruct V as [x X].
   rewrite (ReadRoute.bit_value _ _ _ _ (PtwHit.equal _ _ H _ _ _ 3 _ _ _ 1 D8 X ltac:(split;[lia|reflexivity]))),
    (ReadRoute.bit_value _ _ _ _ (PtwHit.equal _ _ H _ _ _ 3 _ _ _ 3 D9 X ltac:(split;[lia|reflexivity]))).
   rewrite Z.eqb_eq,Z.eqb_neq. lia.
 }
 pose proof (tap_bit _ _ H _ _ _ (width_of _ _ _ D8)) as P.
 pose proof (tap_bit _ _ H _ _ _ (width_of _ _ _ D9)) as Q.
 rewrite (PipelineLoadWakePmux.choose _ _ H U _ _ _ _ _ _ 33 _ _ _ _ ltac:(lia) D7 I12 P Q
    (good_tap _ _ H 33 (t (p 14%nat) 35 0) ltac:(lia) ltac:(split;[exact (width_of _ _ _ D14)|cbn [t offset size];lia]))
    (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ D16)) N).
 destruct (flag st (id (p 8%nat))).
 - cbn [pick t key offset].
   refine (transfer _ (word st (id (p 14%nat))) _ _ _).
   + intros i I. unfold bitSlice. rewrite Z.land_spec,Z.shiftr_0_r.
     change (Z.lnot (Z.shiftl (-1) (0+33-0))) with (Z.ones 33).
     now rewrite Z.ones_spec_low,andb_true_r by lia.
   + rewrite (PipelineLoadFallback.pass _ _ H U _ 35 _ _ _ ltac:(lia) I20 D14 (width_of _ _ _ D19) P).
     pose proof (tap_bit _ _ H _ _ _ W25) as B.
     pose proof (PipelineFillPending.cat d st (op (p 29%nat)) (op (p 30%nat)) 2 33 _ _ ltac:(lia) ltac:(lia)
      (PhysicalPc.get _ _ H _ _ _ _ W29) (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ D30))) as M.
     rewrite (ExLoadResponse.conditional _ _ H _ 35 _ _ _ _ _ 0 ltac:(lia) D19 B M ltac:(split;[lia|reflexivity])).
     destruct (flag st (id (p 25%nat)));[|apply lit].
     refine (transfer _ (word st (id (p 30%nat))) _ _ _);[intros;apply below;lia|].
     rewrite (PipelineLoadFallback.pass _ _ H U _ 33 _ _ _ ltac:(lia) I32 D30 (width_of _ _ _ D34) P),
      (PipelineLoadFallback.pass _ _ H U _ 33 _ _ _ ltac:(lia) I42 D34 (width_of _ _ _ D40) B).
     exact (leaf d st H _ _ _ _ W35 W36 D40 (Left eq_refl eq_refl)).
 - destruct (flag st (id (p 9%nat)));[|apply lit].
   rewrite (PipelineLoadFallback.pass _ _ H U _ 33 _ _ _ ltac:(lia) I24 D16 (width_of _ _ _ D23) Q).
   exact (leaf d st H _ _ _ _ W37 W38 D23 (Right eq_refl eq_refl)).
 }
 pose proof (tap_bit _ _ H _ _ _ W1) as B.
 unfold cond in D0. destruct (Nat.eqb_spec n 0) as [->|N].
 - rewrite (ExLoadResponse.conditional _ _ H _ 43 _ _ _ _ _ _ ltac:(lia) D0 B (PhysicalPc.get _ _ H _ _ _ _ (K ltac:(lia))) Y).
   destruct (flag st (id (p 1%nat)));[apply Tail;auto;lia|apply R;auto].
 - destruct (Nat.eqb_spec n 4) as [->|J].
   + rewrite (ExLoadResponse.conditional _ _ H _ 43 _ _ _ _ _ 0 ltac:(lia) D0 B Y ltac:(split;[lia|reflexivity])).
     destruct (flag st (id (p 1%nat)));[apply R;auto|apply lit].
   + rewrite (ExLoadResponse.conditional _ _ H _ 43 _ _ _ _ _ _ ltac:(lia) D0 B Y (PhysicalPc.get _ _ H _ _ _ _ (K J))).
     destruct (flag st (id (p 1%nat)));[apply R;auto|apply Tail;auto].
Qed.
End Logic.
End PipelineLoadHeldStage.
