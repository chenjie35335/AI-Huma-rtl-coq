From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutNpcDeepPartSelect HumaDutNpcDeepPartMux HumaDutNpcDeepPartSC
 HumaDutStqFastTypeScShift HumaDutNpcDeepPartSource.

From Huma Require Import HumaDutNpcDeepLdIqOpen HumaDutStqFastTypeQPlain HumaDutStqFastTypeScFire
 HumaDutStqFastTypeAmoPermit HumaDutSqNextPermit HumaDutStqProtocol HumaDutLoadHistory.
Module NpcDeepLdIqNoSc.
Import NpcDeepPartSelect StqFastTypeScShift NpcDeepPartMux.
Theorem excluded init env s j n :
 DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j ->
 (0<j)%nat -> DutTrace.signal (env j) reset_n_id 1 1 ->
 ~ NpcDeepPartSource.read_sc (fst(s j)) n.
Proof.
 intros L N0 J Power (c&I&_&A&D). set (st:=fst(s j)) in *.
 assert (Y:exists i p,(i<4)%nat /\ attached c i p).
 { assert (H0: exists x, In x (List.combine (seq O 4) paths) /\ attached c (fst x) (snd x)).
   { revert I. pose proof table as K. induction K as [|a b u v P K IH];[contradiction|].
     intros [E|E];[subst a;exists b;split;[now left|exact P]|destruct (IH E) as (z&M&G);exists z;split;[now right|exact G]]. }
   destruct H0 as [[i p] [M G]]. pose proof (in_combine_l _ _ _ _ M) as Z. apply in_seq in Z.
   exists i,p. split;[lia|exact G]. }
 destruct Y as (i&p&N&U&V&T&R&X&F&K).
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 rewrite X in A. destruct (proj2 (proj2 (zero d st H _ _ U (zero d st H _ _ V
   (zero d st H _ _ T (primary d st H _ R))))) A) as [M E].

 destruct (NpcDeepPartSC.selected _ _ _ _ L J M) as [P Q].
 pose proof (NpcDeepLdIqOpen.lifetime _ _ _ _ _ L N0 J Power P Q) as Life.
 assert (Plain:StqFastTypeAmoPermit.sources env s j (target st)).
 { assert (V0:StqProtocol.stores (LoadHistory.key 35)=true) by reflexivity.
   exact (StqFastTypeAmoPermit.instructions _ _ _ _ _ V0
     (StqFastTypeQPlain.linked_plain _ _ _ _ _ _ L N0 V0)). }
 pose proof (proj1 (StqFastTypeAmoPermit.control _ _ _ _ _ L P (conj Life Plain))) as Z.
 rewrite <- (proj1 (SqNextPermit.reconstruction _ _ _ _ _ L P)) in Z.
 exact (Bool.diff_true_false (eq_trans (eq_sym (StqFastTypeScFire.winner _ _ H _ P M eq_refl)) Z)).
Qed.
End NpcDeepLdIqNoSc.
