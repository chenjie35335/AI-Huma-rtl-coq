From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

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
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutArbBus.

From Huma Require Import HumaDutMatchFtqLogic.
From Huma Require Import HumaDutPtwNextDrobCheck HumaDutMatchDiagTrace HumaDutStqWrite.
From Huma Require Import HumaDutPtwNextDPaths.
From Huma Require Import HumaDutPtwNextDChoice.
From Huma Require Import HumaDutPtwNextDChain.
From Huma Require Import HumaDutNpcDeepStaTlbChainPpn HumaDutNpcBankCheck HumaDutResultCheck.
From Huma Require Import HumaDutNpcDeepStaTlbSource HumaDutPipelineDataLevel HumaDutNpcDeepStaTlbPath HumaDutNpcDeepStaTlbPropagate HumaDutPtwNextDSolve HumaDutPc.
Module PipelineDataHeight.
Import ArbBus PtwDrobCheck PtwDPaths PtwDChoice PtwDChain PtwDSolve NpcDeepStaTlbChainPpn Select NpcDeepStaTlbSource.
Lemma specific d st x: observed d st -> circuit (ResultCheck.cache (page_mask 0 ps)) x=true ->
 valid (incoming x) /\ width (incoming x)=61 /\ valid (tail x) /\
 word st (id (terminal x))=(if flag st (id (gate x)) then val st (incoming x)
 else parts (parts (parts 1 (val st global) 1 1) (val st header) 2 10) (val st (tail x)) 12 49).
Proof.
 intros H A. unfold circuit in A. apply andb_prop in A as [A D]. apply andb_prop in A as [A Y].
 apply andb_prop in A as [A W]. apply Z.eqb_eq in W.
 apply andb_prop in A as [A C]. apply andb_prop in A as [A B]. apply andb_prop in A as [G A].
 apply NpcBankCheck.width_ok in Y. apply NpcBankCheck.drive_ok in D.
 apply NpcBankCheck.bus_ok in C,B,A,G.
 pose proof (evaluate d st _ H C) as I. rewrite W in I.
 assert (O:good d st 1 (RV.lit 1 1) 1) by (split;[lia|reflexivity]).
 pose proof (compose _ _ 1 1 _ _ _ _ O (evaluate d st _ H G) ltac:(lia) ltac:(lia)) as T.
 pose proof (compose _ _ 2 10 _ _ _ _ T (evaluate d st _ H A) ltac:(lia) ltac:(lia)) as U.
 pose proof (compose _ _ 12 49 _ _ _ _ U (evaluate d st _ H B) ltac:(lia) ltac:(lia)) as V.
 pose proof (MatchFtqBus.same _ _ _ _ _ (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ D ltac:(lia)
    (tap_bit _ _ H _ _ _ Y) I V)) as F.
 refine (conj C (conj W (conj B _))). exact F.
Qed.

Lemma at49 a b c d : Z.testbit (parts (parts a (parts b c 9 1) 2 10) d 12 49) 49=Z.testbit c 0.
Proof.
 assert (E : forall x o, 0<=o -> Z.testbit (StqWrite.cut x o 1) 0=Z.testbit x o).
 { intros x o O. unfold StqWrite.cut. rewrite MatchDiagTrace.slice_bits by lia. reflexivity. }
 rewrite <- E by lia. rewrite !StqWrite.cut_split by lia. exact (E c 0 ltac:(lia)).
Qed.
Lemma source d st x : observed d st -> circuit (ResultCheck.cache (page_mask 0 ps)) x=true ->
 (id(prev x)<>0 -> sense st (id(prev x),50)=sense st (271553,0)) ->
 sense st (id(terminal x),49)=sense st (271553,0).
Proof.
 intros H A P. destruct (specific _ _ _ H A) as (C&W&B&F).
 change (Z.testbit (word st (id (terminal x))) 49=sense st (271553,0)).
 rewrite F. destruct (flag st (id(gate x))).
 - rewrite at_bit by (try exact C;lia). unfold incoming.
   destruct (id(prev x)=?0) eqn:R;[reflexivity|]. apply P. now apply Z.eqb_neq.
 - exact (at49 (parts 1 (val st global) 1 1) (pick st 9 (ReadZero.t (w 235481 848 840) 32 22)) (word st 271553) (val st (tail x))).
Qed.
Lemma step d st i (H:observed d st) (U:routed d st) (I:(i<7)%nat):
 let x:=port i in let r:=relay_of x in
 (id(prev x)<>0 -> sense st (id(prev x),50)=sense st (271553,0)) ->
 sense st (fst(dest(body r)),50)=sense st (271553,0).
Proof.
 intros x r P. destruct (NpcDeepStaTlbPropagate.row i I) as [[A B] C]. fold x r in A,B,C.
 pose proof (proj1 (forallb_forall _ _) PipelineDataLevel.all r C) as M.
 unfold PipelineDataLevel.test in M. rewrite NpcDeepStaTlbPath.cached in M.
 refine (NpcDeepStaTlbPath.sound _ _ _ H U (sense st (271553,0)) _ _ _ _ _ M).
 - rewrite A,B. cbn [app In]. intros p [<-|[<-|X]];[reflexivity| |].
   + exact (source _ _ x H (proj1 (forallb_forall _ _) checked i (proj2 (in_seq 7 0 i) ltac:(lia))) P).
   + destruct (id(prev x)=?0) eqn:Y;[contradiction|]. destruct X as [<-|[]]. apply P. now apply Z.eqb_neq.
 - intros a b [].
Qed.
Lemma depth d st (H:observed d st) (U:routed d st): StqWrite.cut (word st 284384) 50 1=word st 271553.
Proof.
 pose proof (step d st 0%nat H U ltac:(lia) ltac:(intro X; apply False_rect; apply X; reflexivity)) as B0.
 pose proof (step d st 1%nat H U ltac:(lia) (fun _=>B0)) as B1.
 pose proof (step d st 2%nat H U ltac:(lia) (fun _=>B1)) as B2.
 pose proof (step d st 3%nat H U ltac:(lia) (fun _=>B2)) as B3.
 pose proof (step d st 4%nat H U ltac:(lia) (fun _=>B3)) as B4.
 pose proof (step d st 5%nat H U ltac:(lia) (fun _=>B4)) as B5.
 pose proof (step d st 6%nat H U ltac:(lia) (fun _=>B5)) as B6.
 pose proof (proj1 (PhysicalPc.get _ _ H 271553 1 874 301 ltac:(vm_compute;auto))) as E.
 apply Z.bits_inj'. intros i I. unfold StqWrite.cut. rewrite MatchDiagTrace.slice_bits by lia.
 rewrite (proj2 (Z.ltb_ge i 0) I). destruct (1<=?i) eqn:G.
 - apply Z.leb_le in G. rewrite <- (Z.mod_small _ _ E),Z.mod_pow2_bits_high by lia. reflexivity.
 - apply Z.leb_gt in G. assert (i=0) by lia. subst i. exact B6.
Qed.
End PipelineDataHeight.
