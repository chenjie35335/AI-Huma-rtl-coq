From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutBus.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutExLoadResponse.

From Huma Require Import HumaDutNpcDeepLdIqLsuValid.

From Huma Require Import HumaDutPipelineWriteReq.

From Huma Require Import HumaDutPipelineDcwCone HumaDutPipelineDcwCert.
From Huma Require Import HumaDutPipelineDcwBridge HumaDutPipelineWriteWinner HumaDutStqWrite HumaDutInput HumaDutArbBus HumaDutExDivZero HumaNative.
Module PipelineDcw.
Import PipelineDcwCone PipelineDcwCert NpcDeepLdIqLsuValid PipelineWriteReq.
Definition at_code i:=match i with
 |14%nat=>(283786,283902,283788)|15%nat=>(283519,283637,283521)
 |16%nat=>(283225,283351,283227)|_=>(282925,283052,282927) end.
Lemma rows i:(14<=i<18)%nat -> let ' ((a,b),c):=at_code i in
 In (a,1) (high i) /\ In (a,0) (low i) /\ In (b,0) (PipelineDcwCert.last i) /\
 forall st, ArbBus.val st (bits (line i))=parts (word st a) (parts (word st b) (word st c) 1 9) 2 10.
Proof.
 intro I. assert (i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) as [->|[->|[->| ->]]] by lia;
 (split;[left;reflexivity|split;[left;reflexivity|split;[left;reflexivity|intro;reflexivity]]]).
Qed.
Lemma sliced a b c:Z.testbit a 1=true -> Z.testbit a 0=false -> Z.testbit b 0=false ->
 StqWrite.cut (parts a (parts b c 1 9) 2 10) 9 3=4.
Proof.
 intros A B C. unfold StqWrite.cut. rewrite bitSlice_alt by lia. unfold bitSlice'.
 replace (9+3-9) with 3 by lia. rewrite <- Z.shiftr_div_pow2 by lia.
 apply Z.bits_inj. intro j. destruct (Z_lt_ge_dec j 0);[rewrite !Z.testbit_neg_r by lia;reflexivity|].
 destruct (Z_lt_ge_dec j 3).
 - rewrite Z.mod_pow2_bits_low,Z.shiftr_spec by lia. unfold parts.
   destruct (Z_lt_ge_dec (j+9) 10).
   + assert (j=0) by lia. subst j.
     rewrite Z.lor_spec,Z.shiftl_spec_low,Z.mod_pow2_bits_low,Z.lor_spec,Z.shiftl_spec,Z.mod_pow2_bits_low,
       Z.mod_pow2_bits_high by lia. change (false || (Z.testbit b 0 || false)=false). rewrite C;reflexivity.
   + rewrite Z.lor_spec,Z.shiftl_spec,Z.mod_pow2_bits_low,Z.mod_pow2_bits_high by lia.
     assert (j=1 \/ j=2) as [->| ->] by lia;
     [change (Z.testbit a 0 || false=false);rewrite B|change (Z.testbit a 1 || false=true);rewrite A];reflexivity.
 - rewrite Z.mod_pow2_bits_high by lia. symmetry. replace 4 with (4 mod 2^3) by reflexivity. apply Z.mod_pow2_bits_high;lia.
Qed.
Theorem fired init env s j i:DutTrace.legal init env s (S j) -> (14<=i<18)%nat ->
 flag (fst(s j)) (id (send (row i)))=true -> PipelineWriteWinner.code (fst(s(S j))) i=4.
Proof.
 intros L I E. set (st:=fst(s(S j))).
 destruct (DutInput.at_edge _ _ _ _ L) as [d [H [M K]]].
 assert (R:routed d st).
 { intros f p n U. unfold input_at in U.
   destruct (row_at inputs p n) as [[j' w b a e]|] eqn:X; [|contradiction].
   destruct a; [contradiction|]. change (j'=f) in U. subst f.
   destruct (K _ _ _ X) as [u [_ V]]. eexists. exact (eq_trans (M _ _ _ X) V). }
 destruct (PipelineDcwBridge.transition _ _ _ _ _ _ L I E H) as [Act G].
 destruct (NpcDeepLdIqLsuValid.checked i I) as [(_&A&B&W&_&_&D&V) _].
 pose proof (ArbBus.evaluate _ _ _ H B) as F. rewrite W in F.
 unfold PipelineWriteWinner.code,st.
 rewrite (ExLoadResponse.conditional _ _ H _ 12 _ _ _ _ _ 0 ltac:(lia) D
   (tap_bit _ _ H _ _ _ A) F ltac:(split;[lia|reflexivity])),Act.
 pose proof (cert _ I) as T. unfold PipelineDcwCert.test in T. rewrite !andb_true_iff in T. destruct T as [[X Y] Z].
 pose proof (rows _ I) as W0. destruct (at_code i) as [[a b] c]. destruct W0 as (Hi&Lo&La&Val).
 rewrite Val. apply sliced.
 - exact (correct d st _ _ _ (ExDivZero.prepared _) H G R _ X _ _ Hi).
 - exact (correct d st _ _ _ (ExDivZero.prepared _) H G R _ Y _ _ Lo).
 - exact (correct d st _ _ _ (ExDivZero.prepared _) H G R _ Z _ _ La).
Qed.
End PipelineDcw.
