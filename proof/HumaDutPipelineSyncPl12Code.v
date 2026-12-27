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
From Huma Require Import HumaDutNpcDeepLdIqLsuHasData.
Module PipelineSyncPl12Code.
Import PipelineDcwPins NpcDeepLdIqLsuValid NpcDeepLdIqLsuStage PipelineDcwCone ExDivZero PipelineDcwBridge.
Definition cases i:= [(id (PipelineDcwPins.pf (pins i)),true);(id (act (line i)),true)].

Definition guards:=cases.
Definition above i:=firstn 2 (PipelineDcwCert.high i).
Definition mid i:=firstn 2 (PipelineDcwCert.low i).
Definition lo i:=firstn 2 (PipelineDcwCert.last i).
Definition test i:=let m:=prepare (PipelineDcwCert.pages i) in let g:=guards i in
 proof m g false (above i) && proof m g false (mid i) && proof m g true (lo i).
Lemma cert i:(14<=i<18)%nat -> test i=true.
Proof.
 intro I. assert (i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) as [->|[->|[->| ->]]] by lia;
 vm_compute;reflexivity.
Qed.
Lemma control d st i:observed d st -> (14<=i<18)%nat -> flag st (id (act (line i)))=true ->
 word st (id (latch (line1 i)))=2 -> controls d st (guards i).
Proof.
 intros H I F T. unfold guards.
 destruct (wires i I) as (_&_&_&_&_&_&_&_&_&_&_&_&_&XI&XC&XB&TI&TC&TB&Z&V&P&M).
 pose proof (tap_bit _ _ H _ _ _ V) as RV. rewrite F in RV.
 pose proof (ExLoadAgSelect.equal _ _ H (pin (PipelineDcwPins.pf (pins i))) 2 _ _ _ 2 P
   (PhysicalPc.get _ _ H _ _ _ _ Z) ltac:(split;[lia|reflexivity])) as RP.
 pose proof (ExLoadAgSelect.equal _ _ H (pin (miss (pins i))) 2 _ _ _ 1 M
   (PhysicalPc.get _ _ H _ _ _ _ Z) ltac:(split;[lia|reflexivity])) as RM.
 rewrite T in RP,RM.
 intros k b U0. cbn [cases In] in U0.
 destruct U0 as [Q|[Q|[]]];injection Q as <- <-;[exact RP|exact RV].
Qed.
Lemma sliced a b c:Z.testbit a 1=false -> Z.testbit a 0=false -> Z.testbit b 0=true ->
 StqWrite.cut (parts a (parts b c 1 9) 2 10) 9 3=1.
Proof.
 intros A B C. unfold StqWrite.cut. rewrite bitSlice_alt by lia. unfold bitSlice'.
 replace (9+3-9) with 3 by lia. rewrite <- Z.shiftr_div_pow2 by lia.
 apply Z.bits_inj. intro j. destruct (Z_lt_ge_dec j 0);[rewrite !Z.testbit_neg_r by lia;reflexivity|].
 destruct (Z_lt_ge_dec j 3).
 - rewrite Z.mod_pow2_bits_low,Z.shiftr_spec by lia. unfold parts.
   destruct (Z_lt_ge_dec (j+9) 10).
   + assert (j=0) by lia. subst j.
     rewrite Z.lor_spec,Z.shiftl_spec_low,Z.mod_pow2_bits_low,Z.lor_spec,Z.shiftl_spec,Z.mod_pow2_bits_low,
       Z.mod_pow2_bits_high by lia. change (false || (Z.testbit b 0 || false)=true). rewrite C;reflexivity.
   + rewrite Z.lor_spec,Z.shiftl_spec,Z.mod_pow2_bits_low,Z.mod_pow2_bits_high by lia.
     assert (j=1 \/ j=2) as [->| ->] by lia;
     [change (Z.testbit a 0 || false=false);rewrite B|change (Z.testbit a 1 || false=false);rewrite A];reflexivity.
 - rewrite Z.mod_pow2_bits_high by lia. symmetry. replace 1 with (1 mod 2^3) by reflexivity. apply Z.mod_pow2_bits_high;lia.
Qed.
Lemma rows i:(14<=i<18)%nat -> let ' ((a,b),c):=PipelineDcw.at_code i in
 In (a,1) (above i) /\ In (a,0) (mid i) /\ In (b,0) (lo i) .
Proof.
 intro I. assert (i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) as [->|[->|[->| ->]]] by lia;
 (split;[left;reflexivity|split;[left;reflexivity|left;reflexivity]]).
Qed.
Theorem fault init env s j i:DutTrace.legal init env s j -> (14<=i<18)%nat ->
 NpcDeepLdIqLsuPairs.valid (fst(s j)) i=true -> word (fst(s j)) (NpcDeepLdIqLsuHasData.status i)=2 ->
 PipelineWriteWinner.code (fst(s j)) i=1.
Proof.
 intros L I Act E. set (st:=fst(s j)).
 destruct (DutInput.at_edge _ _ _ _ L) as [d [H [M K]]].
 assert (R:routed d st).
 { intros f p n U. unfold input_at in U.
   destruct (row_at inputs p n) as [[j' w b a e]|] eqn:X; [|contradiction].
   destruct a; [contradiction|]. change (j'=f) in U. subst f.
   destruct (K _ _ _ X) as [u [_ V]]. eexists. exact (eq_trans (M _ _ _ X) V). }
 assert (Z: NpcDeepLdIqLsuHasData.status i=id (latch (line1 i))).
 { assert (i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) as [->|[->|[->| ->]]] by lia;reflexivity. }
 rewrite Z in E. clear Z.
 pose proof (control d st i H I Act E) as G. unfold NpcDeepLdIqLsuPairs.valid in Act.
 destruct (NpcDeepLdIqLsuValid.checked i I) as [(_&A&B&W&_&_&D&V) _].
 pose proof (ArbBus.evaluate _ _ _ H B) as F. rewrite W in F.
 unfold PipelineWriteWinner.code,st.
 rewrite (ExLoadResponse.conditional _ _ H _ 12 _ _ _ _ _ 0 ltac:(lia) D
   (tap_bit _ _ H _ _ _ A) F ltac:(split;[lia|reflexivity])),Act.
 pose proof (cert _ I) as T. unfold test in T. rewrite !andb_true_iff in T. destruct T as [[X Y] Z].
 pose proof (PipelineDcw.rows _ I) as W0. pose proof (rows _ I) as W1.
 destruct (PipelineDcw.at_code i) as [[a b] c]. destruct W0 as (_&_&_&Val). destruct W1 as (Hi&Lo&La).
 rewrite Val. apply sliced.
 - exact (correct d st _ _ _ (ExDivZero.prepared _) H G R _ X _ _ Hi).
 - exact (correct d st _ _ _ (ExDivZero.prepared _) H G R _ Y _ _ Lo).
 - exact (correct d st _ _ _ (ExDivZero.prepared _) H G R _ Z _ _ La).
Qed.
End PipelineSyncPl12Code.
