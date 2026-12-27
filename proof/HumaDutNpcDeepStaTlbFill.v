From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus LoadLogic.

From Huma Require Import HumaDutMatchDiagTrace HumaDutStqWrite.

From Huma Require Import HumaDutNpcDeepStaTlbChainPpn.

From Huma Require Import HumaDutNpcDeepStaTlbPropagate HumaDutNpcDeepStaTlbFault
 HumaDutNpcDeepStaTlbWrite HumaDutPtwNextDWrite HumaDutPtwNextValid HumaDutStq.
Module NpcDeepStaTlbFill.
Import NpcDeepStaTlbPropagate NpcDeepStaTlbChainPpn StqWrite.
Lemma fields d st k :observed d st -> aligned st k ->
 cut (word st k) 29 1=word st 271553 /\ cut (word st k) 9 20=word st 271552.
Proof.
 intros H B. split.
 - pose proof (proj1 (PhysicalPc.get _ _ H 271553 1 874 301 ltac:(vm_compute;auto))) as E.
   apply Z.bits_inj'. intros i I. unfold cut. rewrite MatchDiagTrace.slice_bits by lia.
   rewrite (proj2 (Z.ltb_ge i 0) I). destruct (1<=?i) eqn:G.
   + apply Z.leb_le in G. rewrite <- (Z.mod_small _ _ E),Z.mod_pow2_bits_high by lia. reflexivity.
   + apply Z.leb_gt in G. assert (i=0) by lia. subst i. exact (B 28 ltac:(lia)).
 - pose proof (proj1 (PhysicalPc.get _ _ H 271552 20 874 300 ltac:(vm_compute;auto))) as E.
   apply Z.bits_inj'. intros i I. unfold cut. rewrite MatchDiagTrace.slice_bits by lia.
   rewrite (proj2 (Z.ltb_ge i 0) I). destruct (20<=?i) eqn:G.
   + apply Z.leb_le in G. rewrite <- (Z.mod_small _ _ E),Z.mod_pow2_bits_high by lia. reflexivity.
   + apply Z.leb_gt in G. specialize (B (i+8) ltac:(lia)). unfold ppn in B.
     rewrite (proj2 (Z.eqb_neq (i+8) 28) ltac:(lia)) in B.
     replace (i+8-8) with i in B by lia. replace (i+8+1) with (i+9) in B by lia. exact B.
Qed.
Theorem written init env s j q:DutTrace.legal init env s j ->
 DutTrace.signal (env j) 2 1 1 -> let st:=fst(s j) in PtwDWrite.write st q=true ->
 PtwValid.ready st PtwValid.data_c=true /\ flag st 271550=false /\
 NpcDeepStaTlbWrite.level_in st=word st 271553 /\ NpcDeepStaTlbWrite.page_in st=word st 271552.
Proof.
 intros L R st W. destruct (Stq.on_trace _ _ _ _ L) as [d [H U]]. fold st in H,U.
 unfold st in W. rewrite <-(NpcDeepStaTlbWrite.sync _ _ _ _ q L R) in W. apply andb_prop in W as [W _].
 destruct (NpcDeepStaTlbFault.good_write _ _ H U W) as [X Y].
 exact (conj X (conj Y (fields _ _ 284384 H (proj2(proj2(proj2(paths _ _ H U))))))).
Qed.
End NpcDeepStaTlbFill.
