From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero.
Import LoadLogic ReadZero.

From Huma Require Import HumaDutBus HumaDutLdOwnerPins HumaDutExLoadAgPins HumaDutExLoadArray.
Import ReadZero Bus LoadLogic LdOwnerPins ExLoadAgPins.
Local Opaque ExLoadAgPins.route LdOwnerPins.route ExLoadArray.base.
From Huma Require Import HumaDutNpcDeepLdEval HumaDutResultCheck HumaDutNpcBankCheck.

From Huma Require Import HumaDutPc.
From Huma Require Import HumaDutNpcNextCache.
From Huma Require Import HumaDutPipelineOverlap HumaDutNpcDeepLdWires.
From Huma Require Import HumaDutPipelineWriteDc HumaDutPipelineLoadGroup.
Module PipelineLoadFwdState.
Import ReadZero NpcBankCheck NpcDeepLdEval PipelineOverlap NpcDeepLdWires.
Section Logic.
Variables d st:State.
Hypotheses (H:observed d st) (U:routed d st).
Lemma row p: verify (ResultCheck.cache PipelineOverlap.mask) p=true ->
 flag st (id (p 0%nat))=true -> code st (p 17%nat)=1 -> same d st 9 (p 6%nat).
Proof.
 intros C A B. unfold verify in C. rewrite !andb_true_iff in C.
 destruct C as [[[[[[[[[[[[[[[[[[[[[[a b] c] D0] e] f] g] h] i] j] k] l] m] n] o] P] Q] R] S] T] D1] V] X].
 pose proof (PhysicalPc.get _ _ H _ _ _ _ (width_ok _ _ _ D0)) as Z0.

 pose proof (tap_bit _ _ H _ _ _ (width_ok _ _ _ a)) as F. rewrite A in F.
 destruct (U _ _ _ (NpcNextCache.input_ok _ (NpcNextCache.cache_ok _ _) _ g)) as [v G].
 pose proof (width_ok _ _ _ e) as D.
 assert (Y:0<=code st (p 17%nat)<8) by (unfold code;change (0<=bitSlice (word st (id (p 17%nat))) 12 15<2^(15-12));apply bitSlice_bounds;lia).
 pose proof (priority _ _ H _ _ _ _ _ _ _ _ _ _ _ (drive_ok _ _ _ _ m) G Z0 Y
  (flag3 _ _ H _ _ 2 D ltac:(lia) n) (flag3 _ _ H _ _ 3 D ltac:(lia) o) (flag3 _ _ H _ _ 4 D ltac:(lia) P)
  (flag3 _ _ H _ _ 5 D ltac:(lia) Q) (flag3 _ _ H _ _ 1 D ltac:(lia) R)) as W.
 pose proof (active _ _ H U _ _ _ _ _ (drive_ok _ _ _ _ l) F W f) as Z1.
 pose proof (mux _ _ H _ _ _ 4 _ _ _ true _ _ (drive_ok _ _ _ _ k) ltac:(lia) F Z1 Z0) as Z3.
 cbn beta iota in Z3. rewrite B in Z3. exact Z3.
Qed.
Lemma stage q:0<=q<64 -> PipelineLoadGroup.wbd st q -> same d st 9 (wires q 32%nat).
Proof.
 intros Q [A B]. assert (V:verify (ResultCheck.cache PipelineOverlap.mask) (lane q)=true).
 { pose proof PipelineOverlap.checked as C. cbv zeta in C. rewrite forallb_forall in C.
   specialize (C (Z.to_nat q) ltac:(apply in_seq;lia)). now rewrite Z2Nat.id in C by lia. }
 destruct (row _ V A B) as [X Y].
 split;[exact X|]. unfold op. rewrite <-(proj1 (PipelineWriteDc.linked_q _ Q)). exact Y.
Qed.
End Logic.
From Huma Require Import HumaDutNpcDeepLdGate HumaDutNpcDeepLdMmio HumaDutExLoadAgPins
 HumaDutNpcBankCheck.
From Huma Require Import HumaDutNpcDeepLdEval.
From Huma Require Import HumaDutNpcDeepLdWires.
From Huma Require Import HumaDutNpcDeepLdKeep HumaDutNpcDeepLdResponse HumaDutNpcDeepLdIqRpPipe.
Import NpcDeepLdKeep NpcDeepLdResponse.
Import ReadZero NpcBankCheck NpcDeepLdEval NpcDeepLdWires.
Local Opaque NpcDeepLdGate.route ExLoadAgPins.route wires.
From Huma Require Import HumaDutPipelineWriteRows HumaDutPipelineWriteDc HumaDutPipelineLoadWordMux.
Theorem idle d st q: observed d st -> routed d st -> 0<=q<64 -> PipelineLoadGroup.wbd st q ->
 flag st (id (NpcDeepLdGate.parked (NpcDeepLdGate.route q)))=false.
Proof.
 intros H R Q X.
 pose proof (verified _ Q) as V. unfold check in V. set (p:=wires q) in *.
 destruct (andb_prop _ _ V) as [Va Vb]. clear V.
 destruct (andb_prop _ _ Va) as [Vaa Vab]. clear Va.
 destruct (andb_prop _ _ Vaa) as [Vaaa Vaab]. clear Vaa.
 destruct (andb_prop _ _ Vaaa) as [Vaaaa Vaaab]. clear Vaaa.
 destruct (andb_prop _ _ Vaaaa) as [Vaaaaa Vaaaab]. clear Vaaaa.
 destruct (andb_prop _ _ Vaaaaa) as [C1 C2]. clear Vaaaaa.
 destruct (andb_prop _ _ Vaaaab) as [C3 C4]. clear Vaaaab.
 destruct (andb_prop _ _ Vaaab) as [Vaaaba Vaaabb]. clear Vaaab.
 destruct (andb_prop _ _ Vaaaba) as [C5 C6]. clear Vaaaba.
 apply Z.eqb_eq in C6.
 destruct (andb_prop _ _ Vaaabb) as [C7 Vaaabbb]. clear Vaaabb.
 apply Z.eqb_eq in C7.
 destruct (andb_prop _ _ Vaaabbb) as [C8 C9]. clear Vaaabbb.
 apply Z.eqb_eq in C8.
 apply Z.eqb_eq in C9.
 destruct (andb_prop _ _ Vaab) as [Vaaba Vaabb]. clear Vaab.
 destruct (andb_prop _ _ Vaaba) as [Vaabaa Vaabab]. clear Vaaba.
 destruct (andb_prop _ _ Vaabaa) as [C10 C11]. clear Vaabaa.
 apply Z.eqb_eq in C10.
 apply Z.eqb_eq in C11.
 destruct (andb_prop _ _ Vaabab) as [C12 C13]. clear Vaabab.
 destruct (andb_prop _ _ Vaabb) as [Vaabba Vaabbb]. clear Vaabb.
 destruct (andb_prop _ _ Vaabba) as [C14 C15]. clear Vaabba.
 destruct (andb_prop _ _ Vaabbb) as [C16 Vaabbbb]. clear Vaabbb.
 destruct (andb_prop _ _ Vaabbbb) as [C17 C18]. clear Vaabbbb.
 destruct (andb_prop _ _ Vab) as [Vaba Vabb]. clear Vab.
 destruct (andb_prop _ _ Vaba) as [Vabaa Vabab]. clear Vaba.
 destruct (andb_prop _ _ Vabaa) as [Vabaaa Vabaab]. clear Vabaa.
 destruct (andb_prop _ _ Vabaaa) as [C19 C20]. clear Vabaaa.
 destruct (andb_prop _ _ Vabaab) as [C21 C22]. clear Vabaab.
 destruct (andb_prop _ _ Vabab) as [Vababa Vababb]. clear Vabab.
 destruct (andb_prop _ _ Vababa) as [C23 C24]. clear Vababa.
 destruct (andb_prop _ _ Vababb) as [C25 Vababbb]. clear Vababb.
 destruct (andb_prop _ _ Vababbb) as [C26 C27]. clear Vababbb.
 destruct (andb_prop _ _ Vabb) as [Vabba Vabbb]. clear Vabb.
 destruct (andb_prop _ _ Vabba) as [Vabbaa Vabbab]. clear Vabba.
 destruct (andb_prop _ _ Vabbaa) as [C28 C29]. clear Vabbaa.
 destruct (andb_prop _ _ Vabbab) as [C30 C31]. clear Vabbab.
 destruct (andb_prop _ _ Vabbb) as [Vabbba Vabbbb]. clear Vabbb.
 destruct (andb_prop _ _ Vabbba) as [C32 C33]. clear Vabbba.
 destruct (andb_prop _ _ Vabbbb) as [C34 Vabbbbb]. clear Vabbbb.
 destruct (andb_prop _ _ Vabbbbb) as [C35 C36]. clear Vabbbbb.
 destruct (andb_prop _ _ Vb) as [Vba Vbb]. clear Vb.
 destruct (andb_prop _ _ Vba) as [Vbaa Vbab]. clear Vba.
 destruct (andb_prop _ _ Vbaa) as [Vbaaa Vbaab]. clear Vbaa.
 destruct (andb_prop _ _ Vbaaa) as [Vbaaaa Vbaaab]. clear Vbaaa.
 destruct (andb_prop _ _ Vbaaaa) as [C37 C38]. clear Vbaaaa.
 destruct (andb_prop _ _ Vbaaab) as [C39 C40]. clear Vbaaab.
 destruct (andb_prop _ _ Vbaab) as [Vbaaba Vbaabb]. clear Vbaab.
 destruct (andb_prop _ _ Vbaaba) as [C41 C42]. clear Vbaaba.
 destruct (andb_prop _ _ Vbaabb) as [C43 Vbaabbb]. clear Vbaabb.
 destruct (andb_prop _ _ Vbaabbb) as [C44 C45]. clear Vbaabbb.
 destruct (andb_prop _ _ Vbab) as [Vbaba Vbabb]. clear Vbab.
 destruct (andb_prop _ _ Vbaba) as [Vbabaa Vbabab]. clear Vbaba.
 destruct (andb_prop _ _ Vbabaa) as [C46 C47]. clear Vbabaa.
 destruct (andb_prop _ _ Vbabab) as [C48 C49]. clear Vbabab.
 destruct (andb_prop _ _ Vbabb) as [Vbabba Vbabbb]. clear Vbabb.
 destruct (andb_prop _ _ Vbabba) as [C50 C51]. clear Vbabba.
 destruct (andb_prop _ _ Vbabbb) as [C52 Vbabbbb]. clear Vbabbb.
 destruct (andb_prop _ _ Vbabbbb) as [C53 C54]. clear Vbabbbb.
 destruct (andb_prop _ _ Vbb) as [Vbba Vbbb]. clear Vbb.
 destruct (andb_prop _ _ Vbba) as [Vbbaa Vbbab]. clear Vbba.
 destruct (andb_prop _ _ Vbbaa) as [Vbbaaa Vbbaab]. clear Vbbaa.
 destruct (andb_prop _ _ Vbbaaa) as [C55 C56]. clear Vbbaaa.
 destruct (andb_prop _ _ Vbbaab) as [C57 C58]. clear Vbbaab.
 destruct (andb_prop _ _ Vbbab) as [Vbbaba Vbbabb]. clear Vbbab.
 destruct (andb_prop _ _ Vbbaba) as [C59 C60]. clear Vbbaba.
 destruct (andb_prop _ _ Vbbabb) as [C61 Vbbabbb]. clear Vbbabb.
 destruct (andb_prop _ _ Vbbabbb) as [C62 C63]. clear Vbbabbb.
 destruct (andb_prop _ _ Vbbb) as [Vbbba Vbbbb]. clear Vbbb.
 destruct (andb_prop _ _ Vbbba) as [Vbbbaa Vbbbab]. clear Vbbba.
 destruct (andb_prop _ _ Vbbbaa) as [C64 C65]. clear Vbbbaa.
 destruct (andb_prop _ _ Vbbbab) as [C66 C67]. clear Vbbbab.
 destruct (andb_prop _ _ Vbbbb) as [Vbbbba Vbbbbb]. clear Vbbbb.
 destruct (andb_prop _ _ Vbbbba) as [C68 C69]. clear Vbbbba.
 destruct (andb_prop _ _ Vbbbbb) as [C70 Vbbbbbb]. clear Vbbbbb.
 destruct (andb_prop _ _ Vbbbbbb) as [C71 C72]. clear Vbbbbbb.
 pose proof (stage d st H R q Q X) as H358780.
 pose proof (unequal d st H _ _ _ 3 9 C31 ltac:(lia) ltac:(lia) H358780) as H129662.
 pose proof (andr d st H _ _ _ _ C32 C33 H129662) as H129663.
 pose proof (andl d st H _ _ _ _ C34 C35 H129663) as H129666.
 pose proof (andl d st H _ _ _ _ C36 C37 H129666) as H129668.
 pose proof (andl d st H _ _ _ _ C38 C39 H129666) as H129670.
 pose proof (andl d st H _ _ _ _ C40 C41 H129670) as H129669.
 pose proof (literal d st H _ _ _ 9 _ _ C42 ltac:(lia) H129670 H358780) as H358770.
 pose proof (filler d st H _ _ _ _ _ _ R C43 C44 H129669 H358770) as H358771.
 pose proof (literal d st H _ _ _ 6 _ _ C45 ltac:(lia) H129669 H358771) as H358772.
 pose proof (literal d st H _ _ _ 4 _ _ C46 ltac:(lia) H129668 H358772) as H358767.
 pose proof (unequal d st H _ _ _ 4 9 C47 ltac:(lia) ltac:(lia) H358767) as H129937.
 rewrite <-C11. exact (off_value d st (p 56%nat) H129937).
Qed.
End PipelineLoadFwdState.
