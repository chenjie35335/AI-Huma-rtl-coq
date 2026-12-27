From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutPipelineLoadWordBank HumaDutNpcBankCheck HumaDutResultCheck
 HumaDutReadZero HumaDutLoadCore.
From Huma Require Import HumaDutPipelineLoadWordPins HumaDutPc.
From Huma Require Import HumaDutPipelineLoadWordMux HumaDutPipelineLoadRealign HumaDutLdOwnerRead.
From Huma Require Import HumaDutExLoadMux.
Module PipelineLoadDevice.
Import Bus ReadZero LoadLogic NpcBankCheck PipelineLoadWordPins.
Definition raw:=L 268370 871 1107.
Definition addresses:=[(L 245639 855 788);
 (L 245914 855 1063);
 (L 246189 855 1338);
 (L 246464 855 1613);
 (L 246739 856 229);
 (L 247014 856 504);
 (L 247139 856 629);
 (L 247164 856 654);
 (L 247189 856 679);
 (L 247214 856 704);
 (L 245664 855 813);
 (L 245689 855 838);
 (L 245714 855 863);
 (L 245739 855 888);
 (L 245764 855 913);
 (L 245789 855 938);
 (L 245814 855 963);
 (L 245839 855 988);
 (L 245864 855 1013);
 (L 245889 855 1038);
 (L 245939 855 1088);
 (L 245964 855 1113);
 (L 245989 855 1138);
 (L 246014 855 1163);
 (L 246039 855 1188);
 (L 246064 855 1213);
 (L 246089 855 1238);
 (L 246114 855 1263);
 (L 246139 855 1288);
 (L 246164 855 1313);
 (L 246214 855 1363);
 (L 246239 855 1388);
 (L 246264 855 1413);
 (L 246289 855 1438);
 (L 246314 855 1463);
 (L 246339 855 1488);
 (L 246364 855 1513);
 (L 246389 855 1538);
 (L 246414 855 1563);
 (L 246439 855 1588);
 (L 246489 855 1638);
 (L 246514 856 4);
 (L 246539 856 29);
 (L 246564 856 54);
 (L 246589 856 79);
 (L 246614 856 104);
 (L 246639 856 129);
 (L 246664 856 154);
 (L 246689 856 179);
 (L 246714 856 204);
 (L 246764 856 254);
 (L 246789 856 279);
 (L 246814 856 304);
 (L 246839 856 329);
 (L 246864 856 354);
 (L 246889 856 379);
 (L 246914 856 404);
 (L 246939 856 429);
 (L 246964 856 454);
 (L 246989 856 479);
 (L 247039 856 529);
 (L 247064 856 554);
 (L 247089 856 579);
 (L 247114 856 604)].
Definition va q:=nth (Z.to_nat q) addresses (L 0 0 0).
Definition amount q:=join 5 3 (tap_expr 2 (t (va q) 32 0)) (RV.lit 3 0).
Definition shift q:=let n:=amount q in
 VExprBinOp VBinShl (op raw) (VExprCond (VExprBinOp VBinLt n (RV.lit 32 32)) n (RV.lit 32 32)).
Definition test f n:=let q:=Z.of_nat n in (id (va q)=?LdOwnerRead.ff q 21) &&
 properb f 2 (t (va q) 32 0) && drive f (x (row q)) 32 (shift q).
Definition active:=Eval vm_compute in map (fun n=>existsb (Nat.eqb n) [15;855;856]%nat) (seq 0 857).
Lemma verified:forallb (test (ResultCheck.cache active)) (seq 0 64)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma guard d st e n:ev d st e=NativeStore.value 5 n -> 0<=n<32 ->
 ev d st (VExprCond (VExprBinOp VBinLt e (RV.lit 32 32)) e (RV.lit 32 32))=NativeStore.value 5 n.
Proof.
 intros X Y. unfold ev in *. cbn [evalExpr]. rewrite X.
 assert (E:n=Z.of_nat (Z.to_nat n)) by lia. assert (T:(Z.to_nat n<32)%nat) by lia.
 rewrite E. remember (Z.to_nat n) as i. do 32 (destruct i;[reflexivity|]). lia.
Qed.
Lemma placed d st q:observed d st -> 0<=q<64 ->
 word st (id (x (row q)))=PipelineLoadRealign.position (word st (id raw)) (word st (LdOwnerRead.ff q 21)).
Proof.
 intros H Q. pose proof (proj1 (forallb_forall _ _) verified (Z.to_nat q) ltac:(apply in_seq;lia)) as W.
 unfold test in W. rewrite Z2Nat.id in W by lia. cbv zeta in W.
 destruct (andb_prop _ _ W) as [U D]. destruct (andb_prop _ _ U) as [A P].
 apply Z.eqb_eq in A. apply drive_ok in D.
 destruct (PhysicalPc.get d st H 268370 32 871 1107 ltac:(vm_compute;auto)) as [B X].
 pose proof (proj2 (good_tap _ _ H 2 _ ltac:(lia) (proper_ok _ _ _ P))) as Z.
 pose proof (join_value d st 2 3 _ (RV.lit 3 0) _ 0 ltac:(lia) ltac:(lia) Z eq_refl) as Y.
 change (ev d st (amount q)=NativeStore.value 5 (parts (bitSlice (word st (id (va q))) 0 2) 0 2 3)) in Y.
 rewrite A,PipelineLoadRealign.offset in Y.
 set (o:=PipelineLoadRealign.off (word st (LdOwnerRead.ff q 21))) in *.
 assert (O:0<=o<32) by (unfold o,PipelineLoadRealign.off;pose proof (Z.mod_pos_bound (word st (LdOwnerRead.ff q 21)) 4 ltac:(lia));lia).
 pose proof (guard _ _ _ _ Y O) as G.
 apply (ExLoadMux.write _ _ H _ _ _ (width_of _ _ _ D)).
 apply (compute _ _ H _ _ _ _ _ _ D).
 unfold shift,ev,RV.resize,RV.cast. unfold ev in G. cbn [evalExpr] in G |- *. rewrite G.
 unfold op,node. cbn [evalExpr]. unfold rd in X. change (id raw) with 268370. rewrite X.
 unfold PipelineLoadRealign.position. fold o.
 change (NativeStore.value 32 (Z.land ((Z.shiftl (word st 268370 mod 2^32) (o mod 2^5) mod 2^32) mod 2^32) (Z.ones 32))=
    NativeStore.value 32 (Z.shiftl (word st 268370) o mod 2^32)).
 rewrite (Z.mod_small _ _ B),(Z.mod_small o (2^5) O),Z.land_ones by lia.
 rewrite !Z.mod_mod by lia. reflexivity.
Qed.
Theorem device d st q:observed d st -> 0<=q<64 -> PipelineLoadWordMux.device st q=true ->
 PipelineLoadWordBank.read st q=PipelineLoadRealign.position (word st 268370) (word st (LdOwnerRead.ff q 21)).
Proof.
 intros H Q X. rewrite (PipelineLoadWordMux.select _ _ _ H Q),X. exact (placed _ _ _ H Q).
Qed.
End PipelineLoadDevice.
