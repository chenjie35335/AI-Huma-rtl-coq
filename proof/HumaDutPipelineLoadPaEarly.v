From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import Frame.
From Huma Require Import HumaDutBus.
Import Bus.
From Huma Require Import HumaDutLoadCore.

Import LoadLogic.

From Huma Require Import HumaDutReadZero.

From Huma Require Import HumaDutExLoadAgUpdate HumaDutExLoadAgSelect.
From Huma Require Import HumaDutNpcDeepLdGate HumaDutNpcDeepLdMmio HumaDutExLoadAgPins HumaDutStq
 HumaDutNpcBankCheck HumaDutResultCheck.
From Huma Require Import HumaDutNpcDeepLdEval.
From Huma Require Import HumaDutNpcDeepLdWires.
From Huma Require Import HumaDutPipelineWriteDc HumaDutNpcDeepLdKeep HumaDutNpcDeepLdResponse.
From Huma Require Import HumaDutPipelineWriteState HumaDutPipelineOverlap HumaDutReadRoute HumaDutPc HumaDutNpcNextCache.
Module PipelineLoadPaEarly.
Import PipelineOverlap PipelineWriteState ReadZero NpcBankCheck NpcDeepLdEval NpcDeepLdWires NpcDeepLdKeep PipelineWriteDc.
Local Opaque NpcDeepLdGate.route ExLoadAgPins.route wires lane.
Definition select st q:=flag st (id (lane q 0%nat)).
Definition park st q:=select st q=true -> code st (lane q 17%nat)=2.
Definition clean v:=v=2 \/ v=4 \/ v=5.
Definition after st q:=if select st q then 4 else state st q.
Section Logic.
Variables d st:State.
Hypotheses (H:observed d st) (U:routed d st).
Lemma row p: verify (ResultCheck.cache PipelineOverlap.mask) p=true ->
 flag st (id (p 0%nat))=true -> code st (p 17%nat)=2 -> same d st 4 (p 6%nat).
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
Lemma stage q:0<=q<64 -> select st q=true -> code st (lane q 17%nat)=2 -> same d st 4 (wires q 32%nat).
Proof.
 intros Q A B. assert (V:verify (ResultCheck.cache PipelineOverlap.mask) (lane q)=true).
 { pose proof PipelineOverlap.checked as C. cbv zeta in C. rewrite forallb_forall in C.
   specialize (C (Z.to_nat q) ltac:(apply in_seq;lia)). now rewrite Z2Nat.id in C by lia. }
 destruct (row _ V A B) as [X Y].
 split;[exact X|]. unfold op. rewrite <-(proj1 (linked_q _ Q)). exact Y.
Qed.
End Logic.
Lemma agree q:0<=q<64 -> id (lane q 0%nat)=id (wires q 33%nat).
Proof.
 intro Q. assert (C:forallb (fun n=>let r:=Z.of_nat n in id (lane r 0%nat)=?id (wires r 33%nat)) (seq 0 64)=true) by (vm_compute;reflexivity).
 pose proof (proj1 (forallb_forall _ _) C (Z.to_nat q) ltac:(apply in_seq;lia)) as A.
 cbv beta zeta in A. rewrite Z2Nat.id,Z.eqb_eq in A by lia. exact A.
Qed.
Theorem early d st q : observed d st -> routed d st -> 0<=q<64 ->
 clean (state st q) -> park st q ->
 flag st (id (NpcDeepLdGate.parked (NpcDeepLdGate.route q)))=(after st q=?4) /\
 flag st (id (wires q 27%nat))=false /\
 word st (id (NpcDeepLdGate.earlier (NpcDeepLdGate.route q)))=if ExLoadAgUpdate.accepted st q then 2 else after st q.
Proof.
 intros H R Q X U.
 assert (W:writing st q=false).
 { destruct (writing st q) eqn:W;[|reflexivity].
   pose proof (NpcDeepLdResponse.response d st H q Q W) as T. unfold NpcDeepLdResponse.returning in T.
   destruct X as [X|[X|X]];rewrite X in T;discriminate T. }
 assert (L:2<=state st q<=5) by (unfold clean in X;lia).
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
 pose proof (status d st H (p 41%nat) (state st q) (width_ok _ _ _ C1) ltac:(rewrite C6;reflexivity)) as H245642.
 pose proof (tap_bit _ _ H _ _ _ (width_ok _ _ _ C2)) as H129973.
 pose proof (tap d st H (p 18%nat) q (width_ok _ _ _ C4) Q ltac:(rewrite C9;exact W)) as H282486.
 pose proof (unequal d st H _ _ _ 7 (state st q) C13 ltac:(lia) ltac:(lia) H245642) as H129841.
 pose proof (andl d st H _ _ _ _ C14 C15 H129841) as H129846.
 pose proof (andl d st H _ _ _ _ C16 C17 H129846) as H129849.
 pose proof (andl d st H _ _ _ _ C18 C19 H129849) as H129850.
 pose proof (NpcDeepLdMmio.selected d st q _ H Q (field _ _ C12) (off_value d st (p 57%nat) H129850)) as M.
 pose proof (tap d st H (p 1%nat) q (width_ok _ _ _ C3) Q ltac:(rewrite C8;exact M)) as H129069.

 pose proof (unequal d st H _ _ _ 8 (state st q) C20 ltac:(lia) ltac:(lia) H245642) as H129671.
 pose proof (andr d st H _ _ _ _ C21 C22 H129671) as H129672.
 pose proof (literal d st H _ _ _ 6 _ _ C23 ltac:(lia) H129672 H245642) as H358781.
 set (v:=after st q).
 assert (Y:clean v) by (unfold v,after;destruct (select st q);[now right;left|exact X]).
 assert (H358780:same d st v (p 32%nat)).
 { unfold v,after. destruct (select st q) eqn:F;[exact (stage _ _ H R q Q F (U F))|].
   unfold select in F. rewrite (agree _ Q) in F.
   unfold wiretest in C27. apply drive_ok in C27.
   exact (branch d st H _ _ _ _ _ _ C29 C30 (flag_off _ _ H _ (width_of _ _ _ C27) F) H358781). }
 unfold clean in Y.
 pose proof (unequal d st H _ _ _ 3 v C31 ltac:(lia) ltac:(lia) H358780) as H129662.
 pose proof (andr d st H _ _ _ _ C32 C33 H129662) as H129663.
 pose proof (andl d st H _ _ _ _ C34 C35 H129663) as H129666.
 pose proof (andl d st H _ _ _ _ C36 C37 H129666) as H129668.
 pose proof (andl d st H _ _ _ _ C38 C39 H129666) as H129670.
 pose proof (andl d st H _ _ _ _ C40 C41 H129670) as H129669.
 pose proof (literal d st H _ _ _ 9 _ _ C42 ltac:(lia) H129670 H358780) as H358770.
 pose proof (filler d st H _ _ _ _ _ _ R C43 C44 H129669 H358770) as H358771.
 pose proof (literal d st H _ _ _ 6 _ _ C45 ltac:(lia) H129669 H358771) as H358772.
 pose proof (literal d st H _ _ _ 4 _ _ C46 ltac:(lia) H129668 H358772) as H358767.

 unfold test in C47. apply drive_ok in C47.
 pose proof (ExLoadAgSelect.equal _ _ H (Stq.Pin (id (p 56%nat)) (ReadZero.page (p 56%nat)) (idx (p 56%nat))) 4 _ (RV.lit 4 4) v 4 C47 H358767 ltac:(split;[lia|reflexivity])) as Bit.
 pose proof (literal d st H _ _ _ 0 _ _ C48 ltac:(lia) H282486 H358767) as H129682.
 pose proof (andl d st H _ _ _ _ C49 C50 H282486) as H129775.
 pose proof (andl d st H _ _ _ _ C51 C52 H129775) as H129776.
 pose proof (andl d st H _ _ _ _ C53 C54 H129776) as H129778.
 pose proof (andl d st H _ _ _ _ C55 C56 H129778) as H129780.
 pose proof (andl d st H _ _ _ _ C57 C58 H129780) as H129782.
 pose proof (branch d st H _ _ _ _ _ _ C59 C60 H129782 H129682) as H358736.
 pose proof (unequal d st H _ _ _ 10 v C61 ltac:(lia) ltac:(lia) H358736) as H129788.
 pose proof (andl d st H _ _ _ _ C62 C63 H129788) as H129792.
 pose proof (andl d st H _ _ _ _ C64 C65 H129792) as H129796.
 pose proof (literal d st H _ _ _ 6 _ _ C66 ltac:(lia) H129796 H358736) as H358735.
 pose proof (unequal d st H _ _ _ 10 v C67 ltac:(lia) ltac:(lia) H358735) as H129830.
 pose proof (andr d st H _ _ _ _ C68 C69 H129830) as H129831.
 pose proof (literal d st H _ _ _ 5 _ _ C70 ltac:(lia) H129831 H358735) as H129829.
 unfold mux4 in C71. apply drive_ok in C71.
 pose proof (mux d st H _ _ _ 4 _ _ _ _ 2 _ C71 ltac:(lia) H129973
   ltac:(split;[lia|reflexivity]) H129829) as H129835.
 rewrite C7 in H129835.
 pose proof (literal d st H _ _ _ 8 _ _ C72 ltac:(lia) H129069 H129835) as H129851.

 rewrite <-C10,<-C11. split;[exact (ReadRoute.bit_value _ _ _ _ Bit)|].
 split;[exact (off_value _ _ _ H129668)|].
 exact (same_value d st H (p 0%nat) _ (width_ok _ _ _ C5) H129851).
Qed.
End PipelineLoadPaEarly.
