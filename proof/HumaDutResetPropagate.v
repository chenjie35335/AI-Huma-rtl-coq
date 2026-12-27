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
Module ResetPropagate.
Import Frame NativeStore Bus ExDivZero Unique ResetZero ResetEval.
Lemma empty st:valid st Leaf.
Proof. intros [|j|] A;try discriminate. assert (X:forall i,mem i Leaf=false) by (intro i;induction i;cbn;auto). change (mem j Leaf=true) in A. rewrite X in A. discriminate. Qed.
Lemma more st t k : valid st t -> word st k=0 -> valid st (mark t k).
Proof.
 intros F V. destruct k as [|k|];try exact F. intros [|j|] A;try discriminate.
 destruct (InitialBoot.prior k j t A) as [->|Y];[exact V|exact (F (Zpos j) Y)].
Qed.
Section Pass.
Variables (d st next:State) (m:store) (rst b:bool).
Hypotheses (H:observed d st) (U:DutEdge.updates d st next) (C:consistent m)
 (R:rd d st 2=value 1 (Z.b2z b)) (B:rst=true -> b=false).
Lemma one t (ff:bool) k :valid st t ->
 test m t rst ff k=true -> word (if ff then next else st) k=0.
Proof.
 intros F. unfold test. destruct (get m k) as [[[p n] [j w clk [a|] x]]|] eqn:E;try discriminate.
 intros T. apply andb_true_iff in T as [D T]. pose proof (proj1 (Bool.eqb_true_iff ff clk) D) as Eclk. subst clk.
 destruct (ResetZero.clear m t rst x) as [[]|] eqn:A;try discriminate.
 destruct (ResetEval.eval d st m t rst b H C F R B _ _ A) as [z [V Z]].
 destruct (C _ _ _ _ E) as [Row Eq]. cbn [RV.lhs] in Eq. subst j.
 assert (Y:sfind k (if ff then next else st)=Sret (HMapBits z)).
 { destruct ff.
   - exact (U _ _ _ Row eq_refl eq_refl _ V).
   - exact (NS.driver_value _ _ _ _ _ _ _ (Frame.drive _ _ H) Row eq_refl
      (proj1 (Frame.lookup _ _ H _ _ _ Row)) V). }
 destruct ff;unfold word;rewrite Y;exact (proj1 (Z eq_refl)).
Qed.
Lemma sweep xs t:valid st t ->run m rst t xs=true ->valid st (fold_left mark xs t).
Proof.
 revert t. induction xs as [|k xs IH];intros t F A;[exact F|].
 apply andb_true_iff in A as [P Q]. exact (IH _ (more _ _ _ F (one _ false k F P)) Q).
Qed.
Lemma edge xs t:valid st t ->forallb (test m t rst true) xs=true ->valid next (fold_left mark xs Leaf).
Proof.
 intros F. generalize (empty next). generalize Leaf. induction xs as [|k xs IH];intros u G T;[exact G|].
 apply andb_true_iff in T as [P Q]. exact (IH _ (more _ _ _ G (one _ true k F P)) Q).
Qed.
End Pass.
Import ResetRows.
Lemma requests start env s j: DutTrace.legal start env s (S (S j)) ->
 DutTrace.signal (env j) reset_n_id 1 0 -> valid (fst (s (S j))) final.
Proof.
 intros L R. destruct (ExDivTrace.timing _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H [U [_ X]]]].
 destruct (ExDivTrace.timing _ _ _ _ L) as [d' [H' [U' [_ Y]]]].
 assert (B:true=true -> ExDivTrace.rst env j=false).
 { intros _. unfold ExDivTrace.rst,LoadLogic.flag,word. rewrite (proj2 R). reflexivity. }
 pose proof verified as W. unfold batch in W. apply andb_true_iff in W as [W A].
 apply andb_true_iff in W as [P Q].
 pose proof (prepared locations) as C.
 pose proof (sweep _ _ _ _ _ _ H U C X B before _ (empty _) P) as V.
 pose proof (edge _ _ _ _ _ _ H U C X B flops _ V Q) as G.
 exact (sweep _ _ _ _ false _ H' U' C Y ltac:(discriminate) after _ G A).
Qed.
End ResetPropagate.
