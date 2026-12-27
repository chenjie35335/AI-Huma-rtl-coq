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
From Huma Require Import HumaDutEdge HumaDutReadZero.
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutNpcDeepLdIqLsuValid.
From Huma Require Import HumaDutNpcDeepLdIqLsuStage.
From Huma Require Import HumaDutPipelineWriteReq HumaDutCapture HumaDutExLoadAgSelect HumaDutStq
 HumaDutExMulCapture. Import ExMulCapture.
From Huma Require Import HumaDutPipelineDcwPins.
From Huma Require Import HumaDutPipelineDcwLaunch HumaDutPipelineDcwCone HumaDutPipelineDcwCert.
From Huma Require Import HumaDutPipelineDcwBridge HumaDutPipelineWriteWinner HumaDutStqWrite HumaDutInput HumaDutArbBus HumaDutExDivZero HumaNative HumaDutExLoadResponse HumaDutPipelineLoadPaPort HumaDutPipelineDcw HumaDutPipelineLoadPaMissCert HumaDutNpcDeepLdIqLsuPairs.
Module PipelineLoadPaMiss.
Import PipelineDcwPins NpcDeepLdIqLsuValid NpcDeepLdIqLsuStage PipelineDcwCone PipelineLoadPaMissCert PipelineDcwBridge.
Definition cases i:= [(id (PipelineDcwPins.pf (pins i)),false);(id (miss (pins i)),true);(id (act (line i)),true)].
Lemma signals i:(14<=i<18)%nat -> guards i=cases i.
Proof.
 intro I. assert (i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) as [->|[->|[->| ->]]] by lia;reflexivity.
Qed.
Lemma control d st i:observed d st -> (14<=i<18)%nat -> flag st (id (act (line i)))=true ->
 word st (id (latch (line1 i)))=1 -> controls d st (guards i).
Proof.
 intros H I F T. rewrite (signals _ I).
 destruct (wires i I) as (_&_&_&_&_&_&_&_&_&_&_&_&_&XI&XC&XB&TI&TC&TB&Z&V&P&M).
 pose proof (tap_bit _ _ H _ _ _ V) as RV. rewrite F in RV.
 pose proof (ExLoadAgSelect.equal _ _ H (pin (PipelineDcwPins.pf (pins i))) 2 _ _ _ 2 P
   (PhysicalPc.get _ _ H _ _ _ _ Z) ltac:(split;[lia|reflexivity])) as RP.
 pose proof (ExLoadAgSelect.equal _ _ H (pin (miss (pins i))) 2 _ _ _ 1 M
   (PhysicalPc.get _ _ H _ _ _ _ Z) ltac:(split;[lia|reflexivity])) as RM.
 rewrite T in RP,RM.
 intros k b U0. cbn [cases In] in U0.
 destruct U0 as [Q|[Q|[Q|[]]]];injection Q as <- <-;[exact RP|exact RM|exact RV].
Qed.
Lemma equal a w c:0<=w -> 0<=c<2^w -> (forall n,0<=n<w -> Z.testbit a n=Z.testbit c n) -> a mod 2^w=c.
Proof.
 intros W C Y. apply Z.bits_inj. intro j. destruct (Z_lt_ge_dec j 0);[rewrite !Z.testbit_neg_r by lia;reflexivity|].
 destruct (Z_lt_ge_dec j w).
 - rewrite Z.mod_pow2_bits_low by lia. apply Y;lia.
 - rewrite Z.mod_pow2_bits_high by lia. symmetry. rewrite <-(Z.mod_small c (2^w) C). apply Z.mod_pow2_bits_high;lia.
Qed.
Lemma packed a b c:Z.testbit a 1=false -> Z.testbit a 0=true -> Z.testbit b 0=false ->
 (forall j,0<=j<9 -> Z.testbit c j=false) -> parts a (parts b c 1 9) 2 10=1024.
Proof.
 intros A B C D. unfold parts.
 rewrite (equal a 2 1 ltac:(lia) ltac:(lia)),(equal b 1 0 ltac:(lia) ltac:(lia)),(equal c 9 0 ltac:(lia) ltac:(lia)).
 - reflexivity.
 - intros j J. rewrite Z.bits_0. apply D;lia.
 - intros j J. replace j with 0 by lia. exact C.
 - intros j J. destruct (Z.eq_dec j 0);[subst;exact B|]. replace j with 1 by lia;exact A.
Qed.
Lemma rows i:(14<=i<18)%nat -> let ' ((a,b),c):=PipelineDcw.at_code i in
 In (a,1) (above i) /\ In (a,0) (mid i) /\ In (b,0) (lo i) /\ forall j, In (c,j) (low i j).
Proof.
 intro I. assert (i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) as [->|[->|[->| ->]]] by lia;
 (split;[left;reflexivity|split;[left;reflexivity|split;[left;reflexivity|intro;left;reflexivity]]]).
Qed.
Theorem missed init env s j i:DutTrace.legal init env s j -> (14<=i<18)%nat ->
 NpcDeepLdIqLsuPairs.valid (fst(s j)) i=true -> word (fst(s j)) (id (latch (line1 i)))=1 ->
 PipelineLoadPaPort.payload_value (fst(s j)) i=1024.
Proof.
 intros L I Act E. set (st:=fst(s j)).
 destruct (DutInput.at_edge _ _ _ _ L) as [d [H [M K]]].
 assert (R:routed d st).
 { intros f p n U. unfold input_at in U.
   destruct (row_at inputs p n) as [[j' w b a e]|] eqn:X; [|contradiction].
   destruct a; [contradiction|]. change (j'=f) in U. subst f.
   destruct (K _ _ _ X) as [u [_ V]]. eexists. exact (eq_trans (M _ _ _ X) V). }
 pose proof (control d st i H I Act E) as G. unfold NpcDeepLdIqLsuPairs.valid in Act.
 destruct (NpcDeepLdIqLsuValid.checked i I) as [(_&A&B&W&_&_&D&V) _].
 pose proof (ArbBus.evaluate _ _ _ H B) as F. rewrite W in F.
 unfold PipelineLoadPaPort.payload_value,st.
 rewrite (ExLoadResponse.conditional _ _ H _ 12 _ _ _ _ _ 0 ltac:(lia) D
   (tap_bit _ _ H _ _ _ A) F ltac:(split;[lia|reflexivity])),Act.
 pose proof (cert _ I) as T. unfold test in T. rewrite !andb_true_iff in T. destruct T as [[[X Y] Z] U].
 pose proof (PipelineDcw.rows _ I) as W0. pose proof (rows _ I) as W1.
 destruct (PipelineDcw.at_code i) as [[a b] c]. destruct W0 as (_&_&_&Val). destruct W1 as (Hi&Lo&La&Lw).
 rewrite Val. apply packed.
 - exact (correct d st _ _ _ (ExDivZero.prepared _) H G R _ X _ _ Hi).
 - exact (correct d st _ _ _ (ExDivZero.prepared _) H G R _ Y _ _ Lo).
 - exact (correct d st _ _ _ (ExDivZero.prepared _) H G R _ Z _ _ La).
 - intros j0 J. pose proof (proj1 (forallb_forall _ _) U (Z.to_nat j0) ltac:(apply in_seq;lia)) as A0.
   cbv beta in A0. rewrite Z2Nat.id in A0 by lia. exact (correct d st _ _ _ (ExDivZero.prepared _) H G R _ A0 _ _ (Lw _)).
Qed.
End PipelineLoadPaMiss.
