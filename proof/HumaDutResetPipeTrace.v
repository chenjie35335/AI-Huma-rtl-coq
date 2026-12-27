From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From coqutil.Z Require Import BitOps.
Local Open Scope Z_scope.
From Huma Require Import HumaDutExDivZero HumaDutExDivShape.
From Huma Require Import HumaDutResetZero.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus.
From Huma Require Import HumaDutResetEval HumaDutResetRows HumaDutInitialBoot HumaDutEdge HumaDutExDivTrace HumaDutLoadCore.
From Huma Require Import HumaDutResetPipeRows HumaDutResetPropagate HumaDutInput.
From Huma Require Import HumaDutResetPipeMux.
Module ResetPipe.
Import Frame NativeStore Bus ExDivZero Unique ResetZero ResetEval ResetPropagate ResetPipeRows ResetPipeMux.
Lemma external_zero start env s k : DutTrace.legal start env s k ->
 valid (fst (s k)) t_middle -> forallb (marked t_middle) [167862;330488]=true ->
 valid (fst (s k)) t_external.
Proof.
 intros L. destruct (DutInput.at_edge _ _ _ _ L) as [d [H [I D]]].
 assert (E:row_at inputs 8 1199=Some (RV.Eqn 381795 8 false None (RV.resize 8 (RV.lit 1 0)))) by (vm_compute;reflexivity).
 destruct (D _ _ _ E) as [x [_ V]].
 exact (bypass _ _ H x (eq_trans (I _ _ _ E) V)).
Qed.
Lemma empty_inputs start env s j : DutTrace.legal start env s (S (S (S (S j)))) ->
 DutTrace.signal (env j) reset_n_id 1 0 ->
 word (fst (s (S (S (S j))))) 57664=0 /\ word (fst (s (S (S (S j))))) 235779=0.
Proof.
 intros L R. pose proof (DutEdge.previous _ _ _ _ L) as L3.
 pose proof (DutEdge.previous _ _ _ _ L3) as L2. pose proof (DutEdge.previous _ _ _ _ L2) as L1.
 destruct (ExDivTrace.timing _ _ _ _ L1) as [d0 [H0 [U0 [_ X0]]]].
 destruct (ExDivTrace.timing _ _ _ _ L2) as [d1 [H1 [U1 [_ X1]]]].
 destruct (ExDivTrace.timing _ _ _ _ L3) as [d2 [H2 [U2 [_ X2]]]].
 destruct (ExDivTrace.timing _ _ _ _ L) as [d3 [H3 [U3 [_ X3]]]].
 assert (B:true=true -> ExDivTrace.rst env j=false).
 { intros _. unfold ExDivTrace.rst,LoadLogic.flag,word. rewrite (proj2 R). reflexivity. }
 pose proof verified as W. unfold audit in W.
 apply andb_true_iff in W as [W J].
 apply andb_true_iff in W as [W G].
 apply andb_true_iff in W as [W E].
 apply andb_true_iff in W as [W B3].
 apply andb_true_iff in W as [W D].
 apply andb_true_iff in W as [W B2].
 apply andb_true_iff in W as [W K].
 apply andb_true_iff in W as [W Y].
 apply andb_true_iff in W as [W M].
 apply andb_true_iff in W as [W T].
 apply andb_true_iff in W as [W F].
 apply andb_true_iff in W as [W P].
 apply andb_true_iff in W as [A B1].
 pose proof (prepared locations) as C.
 pose proof (sweep _ _ _ _ _ _ H0 U0 C X0 B wave0 _ (empty _) A) as V0.
 pose proof (edge _ _ _ _ _ _ H0 U0 C X0 B reg1 _ V0 B1) as R1.
 pose proof (pair_zero _ _ H1 R1 P) as V1.
 pose proof (sweep _ _ _ _ false _ H1 U1 C X1 ltac:(discriminate) first _ V1 F) as W1.
 pose proof (picks_zero _ _ H1 W1 T) as Z1.
 pose proof (sweep _ _ _ _ false _ H1 U1 C X1 ltac:(discriminate) middle _ Z1 M) as V2.
 pose proof (external_zero _ _ _ _ L1 V2 Y) as V3.
 pose proof (sweep _ _ _ _ false _ H1 U1 C X1 ltac:(discriminate) last _ V3 K) as V4.
 pose proof (edge _ _ _ _ false _ H1 U1 C X1 ltac:(discriminate) reg2 _ V4 B2) as R2.
 pose proof (sweep _ _ _ _ false _ H2 U2 C X2 ltac:(discriminate) wave2 _ R2 D) as W2.
 pose proof (edge _ _ _ _ false _ H2 U2 C X2 ltac:(discriminate) reg3 _ W2 B3) as R3.
 pose proof (sweep _ _ _ _ false _ H3 U3 C X3 ltac:(discriminate) wave3 _ R3 E) as W3.
 exact (conj (W3 _ G) (W3 _ J)).
Qed.
End ResetPipe.
