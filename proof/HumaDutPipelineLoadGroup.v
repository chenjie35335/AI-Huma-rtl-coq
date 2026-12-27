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
From Huma Require Import HumaDutExLoadResponse HumaDutPipelineWriteDc HumaDutNpcDeepLdEligible HumaDutPipelineLoadWordMux
 HumaDutNpcDeepLdKeep HumaDutNpcDeepLdGate HumaDutPipelineWriteState HumaDutNpcDeepLdState
 HumaDutExLoadMux HumaDutNpcDeepLdFlush HumaDutTrace HumaDutEdge HumaDutLdOwnerUpdate
 HumaDutGuard HumaDutReadRoute HumaDutLdOwnerRead.
Module PipelineLoadGroup.
Import ReadZero NpcBankCheck NpcDeepLdEval PipelineOverlap NpcDeepLdWires NpcDeepLdKeep.
Definition group (x:Z) := x=6 \/ x=9 \/ x=10.
Definition wbd st q:=flag st (id (lane q 0%nat))=true /\ code st (lane q 17%nat)=1.
Lemma links:forallb (fun n=>let q:=Z.of_nat n in
 (id (lane q 8%nat)=?id (wires q 37%nat)) &&
 (id (NpcDeepLdEligible.mm (NpcDeepLdEligible.route q))=?id (wires q 38%nat))) (seq 0 64)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque wires lane NpcDeepLdGate.route.
Section Logic.
Variables d st:State.
Hypotheses (H:observed d st) (U:routed d st).
Lemma stage q:0<=q<64 -> ~wbd st q ->
 ~group (word st (id (wires q 37%nat))) -> ~group (word st (id (wires q 32%nat))).
Proof.
 intros Q N T.
 pose proof (proj1 (forallb_forall _ _) links (Z.to_nat q) ltac:(apply in_seq;lia)) as V.
 cbv beta zeta in V. rewrite Z2Nat.id,andb_true_iff,!Z.eqb_eq in V by lia.
 rewrite <- (proj1 V) in T. rewrite <- (proj1 (PipelineWriteDc.linked_q _ Q)).
 assert (C:verify (ResultCheck.cache PipelineOverlap.mask) (lane q)=true).
 { pose proof PipelineOverlap.checked as J. cbv zeta in J. rewrite forallb_forall in J.
   specialize (J (Z.to_nat q) ltac:(apply in_seq;lia)). now rewrite Z2Nat.id in J by lia. }
 unfold wbd in N. set (p:=lane q) in *.
 unfold verify in C. rewrite !andb_true_iff in C.
 destruct C as [[[[[[[[[[[[[[[[[[[[[[a b] c] D0] e] f] g] h] i] j] k] l] m] n] o] P] Q0] R] S] T0] D1] V1] X].
 pose proof (PhysicalPc.get _ _ H _ _ _ _ (width_ok _ _ _ D0)) as Z0.

 pose proof (tap_bit _ _ H _ _ _ (width_ok _ _ _ a)) as F.
 destruct (flag st (id (p 0%nat))) eqn:A.
 2:{ pose proof (ExLoadResponse.conditional _ _ H _ 4 _ _ _ false _ _ ltac:(lia)
       (drive_ok _ _ _ _ k) F (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ (drive_ok _ _ _ _ l))) Z0) as X0.
     now rewrite X0. }
 destruct (U _ _ _ (NpcNextCache.input_ok _ (NpcNextCache.cache_ok _ _) _ g)) as [v G].
 pose proof (width_ok _ _ _ e) as D.
 assert (Y:0<=code st (p 17%nat)<8) by (unfold code;change (0<=bitSlice (word st (id (p 17%nat))) 12 15<2^(15-12));apply bitSlice_bounds;lia).
 pose proof (priority _ _ H _ _ _ _ _ _ _ _ _ _ _ (drive_ok _ _ _ _ m) G Z0 Y
  (flag3 _ _ H _ _ 2 D ltac:(lia) n) (flag3 _ _ H _ _ 3 D ltac:(lia) o) (flag3 _ _ H _ _ 4 D ltac:(lia) P)
  (flag3 _ _ H _ _ 5 D ltac:(lia) Q0) (flag3 _ _ H _ _ 1 D ltac:(lia) R)) as W.
 pose proof (active _ _ H U _ _ _ _ _ (drive_ok _ _ _ _ l) F W f) as Z1.
 pose proof (mux _ _ H _ _ _ 4 _ _ _ true _ _ (drive_ok _ _ _ _ k) ltac:(lia) F Z1 Z0) as Z3.

 cbn beta iota in Z3. rewrite (same_value _ _ H _ _ (width_of _ _ _ (drive_ok _ _ _ _ k)) Z3).
 assert (J:(code st (p 17%nat)=?1)=false) by (apply Z.eqb_neq;intro Z;apply N;auto).
 unfold transition. rewrite J. unfold group in *. repeat destruct (_=?_);lia.
Qed.
Lemma earlier q:0<=q<64 -> writing st q=false -> PipelineLoadWordMux.device st q=false ->
 PipelineLoadWordMux.cached st q=false -> ~group (state st q) -> ~wbd st q ->
 ~group (word st (id (NpcDeepLdGate.earlier (NpcDeepLdGate.route q)))).
Proof.
 intros Q W D C T N.
 pose proof (proj1 (forallb_forall _ _) links (Z.to_nat q) ltac:(apply in_seq;lia)) as V0.
 cbv beta zeta in V0. rewrite Z2Nat.id,andb_true_iff,!Z.eqb_eq in V0 by lia.
 unfold PipelineLoadWordMux.device in D. rewrite (proj2 V0) in D.
 unfold PipelineLoadWordMux.cached,PipelineWriteDc.returned in C. rewrite (proj2 (PipelineWriteDc.linked_q _ Q)) in C.
 pose proof (NpcDeepLdWires.verified _ Q) as V. unfold NpcDeepLdWires.check in V. set (p:=wires q) in *.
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
 destruct (andb_prop _ _ Vaaabb) as [_ Vaaabbb]. clear Vaaabb.
 destruct (andb_prop _ _ Vaaabbb) as [_ C9]. clear Vaaabbb.
 apply Z.eqb_eq in C9.
 destruct (andb_prop _ _ Vaab) as [Vaaba _]. clear Vaab.
 destruct (andb_prop _ _ Vaaba) as [Vaabaa _]. clear Vaaba.
 destruct (andb_prop _ _ Vaabaa) as [C10 _]. clear Vaabaa.
 apply Z.eqb_eq in C10.
 destruct (andb_prop _ _ Vab) as [Vaba Vabb]. clear Vab.
 destruct (andb_prop _ _ Vaba) as [Vabaa Vabab]. clear Vaba.
 destruct (andb_prop _ _ Vabaa) as [_ Vabaab]. clear Vabaa.
 destruct (andb_prop _ _ Vabaab) as [C21 _]. clear Vabaab.
 destruct (andb_prop _ _ Vabab) as [Vababa _]. clear Vabab.
 destruct (andb_prop _ _ Vababa) as [C23 _]. clear Vababa.
 destruct (andb_prop _ _ Vabb) as [Vabba Vabbb]. clear Vabb.
 destruct (andb_prop _ _ Vabba) as [Vabbaa _]. clear Vabba.
 destruct (andb_prop _ _ Vabbaa) as [_ C29]. clear Vabbaa.
 destruct (andb_prop _ _ Vabbb) as [_ Vabbbb]. clear Vabbb.
 destruct (andb_prop _ _ Vabbbb) as [C34 Vabbbbb]. clear Vabbbb.
 destruct (andb_prop _ _ Vabbbbb) as [_ C36]. clear Vabbbbb.
 destruct (andb_prop _ _ Vb) as [Vba Vbb]. clear Vb.
 destruct (andb_prop _ _ Vba) as [Vbaa Vbab]. clear Vba.
 destruct (andb_prop _ _ Vbaa) as [Vbaaa Vbaab]. clear Vbaa.
 destruct (andb_prop _ _ Vbaaa) as [Vbaaaa Vbaaab]. clear Vbaaa.
 destruct (andb_prop _ _ Vbaaaa) as [_ C38]. clear Vbaaaa.
 destruct (andb_prop _ _ Vbaaab) as [C39 C40]. clear Vbaaab.
 destruct (andb_prop _ _ Vbaab) as [Vbaaba Vbaabb]. clear Vbaab.
 destruct (andb_prop _ _ Vbaaba) as [C41 C42]. clear Vbaaba.
 destruct (andb_prop _ _ Vbaabb) as [C43 Vbaabbb]. clear Vbaabb.
 destruct (andb_prop _ _ Vbaabbb) as [C44 C45]. clear Vbaabbb.
 destruct (andb_prop _ _ Vbab) as [Vbaba Vbabb]. clear Vbab.
 destruct (andb_prop _ _ Vbaba) as [Vbabaa Vbabab]. clear Vbaba.
 destruct (andb_prop _ _ Vbabaa) as [C46 _]. clear Vbabaa.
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

 pose proof (status d st H (p 41%nat) (state st q) (width_ok _ _ _ C1) ltac:(rewrite C6;reflexivity)) as S0.
 pose proof (flag_off d st H _ (width_of _ _ _ (drive_ok _ _ _ _ C21)) D) as M.
 pose proof (literal d st H _ _ _ 6 _ _ C23 ltac:(lia) M S0) as S1.
 assert (J:~group (word st (id (p 32%nat)))).
 { apply (stage _ Q N). fold p. now rewrite (same_value _ _ H _ _ (width_of _ _ _ (drive_ok _ _ _ _ C23)) S1). }
 pose proof (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ (drive_ok _ _ _ _ C29))) as S2.
 pose proof (logical _ _ H _ _ _ _ _ (drive_ok _ _ _ _ C38)
   (tap_bit _ _ H _ _ _ (width_of _ _ _ (drive_ok _ _ _ _ C34)))
   (tap_bit _ _ H _ _ _ (width_ok _ _ _ C39))) as X. rewrite C in X.
 pose proof (andl d st H _ _ _ _ C40 C41 X) as H129669.
 pose proof (literal d st H _ _ _ 9 _ _ C42 ltac:(lia) X S2) as H358770.
 pose proof (filler d st H _ _ _ _ _ _ U C43 C44 H129669 H358770) as H358771.
 pose proof (literal d st H _ _ _ 6 _ _ C45 ltac:(lia) H129669 H358771) as H358772.
 pose proof (mux _ _ H _ _ _ 4 _ _ _ _ 4 _ (drive_ok _ _ _ _ C46) ltac:(lia)
   (tap_bit _ _ H _ _ _ (width_of _ _ _ (drive_ok _ _ _ _ C36)))
   ltac:(split;[lia|reflexivity]) H358772) as H358767.
 set (x:=if flag st (id (p 27%nat)) then 4 else word st (id (p 32%nat))) in *.
 assert (Jx:~group x) by (unfold x,group;destruct (flag st (id (p 27%nat)));[lia|exact J]).
 assert (Nx:x<>10) by (intro E;apply Jx;right;right;exact E).
 pose proof (tap d st H (p 18%nat) q (width_ok _ _ _ C4) Q ltac:(rewrite C9;exact W)) as H282486.
 pose proof (literal d st H _ _ _ 0 _ _ C48 ltac:(lia) H282486 H358767) as H129682.
 pose proof (andl d st H _ _ _ _ C49 C50 H282486) as H129775.
 pose proof (andl d st H _ _ _ _ C51 C52 H129775) as H129776.
 pose proof (andl d st H _ _ _ _ C53 C54 H129776) as H129778.
 pose proof (andl d st H _ _ _ _ C55 C56 H129778) as H129780.
 pose proof (andl d st H _ _ _ _ C57 C58 H129780) as H129782.
 pose proof (branch d st H _ _ _ _ _ _ C59 C60 H129782 H129682) as H358736.
 pose proof (PipelineWriteState.unequal d st H _ _ _ 10 _ C61 Nx ltac:(lia) H358736) as H129788.
 pose proof (andl d st H _ _ _ _ C62 C63 H129788) as H129792.
 pose proof (andl d st H _ _ _ _ C64 C65 H129792) as H129796.
 pose proof (literal d st H _ _ _ 6 _ _ C66 ltac:(lia) H129796 H358736) as H358735.
 pose proof (PipelineWriteState.unequal d st H _ _ _ 10 _ C67 Nx ltac:(lia) H358735) as H129830.
 pose proof (andr d st H _ _ _ _ C68 C69 H129830) as H129831.
 pose proof (literal d st H _ _ _ 5 _ _ C70 ltac:(lia) H129831 H358735) as H129829.
 pose proof (tap_bit _ _ H _ _ _ (width_ok _ _ _ C2)) as H129973.
 unfold mux4 in C71. apply drive_ok in C71.
 pose proof (mux d st H _ _ _ 4 _ _ _ _ 2 _ C71 ltac:(lia) H129973
   ltac:(split;[lia|reflexivity]) H129829) as H129835.

 destruct (ReadZero.bool1 _ (proj1 (good_tap _ _ H 1 (ReadZero.t (p 1%nat) 64 q) ltac:(lia)
    ltac:(split;[exact (width_ok _ _ _ C3)|cbn [ReadZero.t offset size];lia])))) as [v E].
 pose proof (proj2 (good_tap _ _ H 1 (ReadZero.t (p 1%nat) 64 q) ltac:(lia)
    ltac:(split;[exact (width_ok _ _ _ C3)|cbn [ReadZero.t offset size];lia]))) as G. rewrite E in G.
 rewrite <-C10,(ExLoadResponse.conditional _ _ H _ 4 _ _ _ v 8 _ ltac:(lia)
    (drive_ok _ _ _ _ C72) G ltac:(split;[lia|reflexivity]) H129835).
 destruct v;[unfold group;lia|]. destruct (flag st (id (p 3%nat)));[unfold group;lia|exact Jx].
Qed.
End Logic.
Theorem entry init env s j q:DutTrace.legal init env s (S j) -> 0<=q<64 ->
 group (state (fst(s(S j))) q) ->
 let st:=fst(s j) in writing st q=false -> PipelineLoadWordMux.device st q=false ->
 PipelineLoadWordMux.cached st q=false -> NpcDeepLdFlush.waking st q=false ->
 ~group (state st q) -> wbd st q.
Proof.
 intros L Q G st W D C A T.
 destruct (ExLoadMux.frame _ _ _ _ (DutEdge.previous _ _ _ _ L)) as (d&H&U). fold st in H,U.
 assert (B:NpcDeepLdState.busy (fst(s(S j))) q=true).
 { change (negb (state (fst(s(S j))) q=?0)=true). unfold group in G. rewrite negb_true_iff,Z.eqb_neq. lia. }
 pose proof (proj2 (NpcDeepLdState.step _ _ _ _ _ L Q B)) as Z.
 change (state (fst(s(S j))) q=word st (id (NpcDeepLdGate.incoming q))) in Z.
 rewrite Z,(NpcDeepLdFlush.forward _ _ H _ Q) in G. fold st in G.
 unfold NpcDeepLdFlush.value_in in G. rewrite A in G.
 assert (E:group (word st (id (NpcDeepLdGate.earlier (NpcDeepLdGate.route q))))).
 { destruct (NpcDeepLdFlush.replay st q),(NpcDeepLdFlush.killed st q),(LdOwnerUpdate.allocated st q);
   try exact G; unfold group in G;lia. }
 destruct (flag st (id (lane q 0%nat))) eqn:F;[destruct (Z.eq_dec (code st (lane q 17%nat)) 1) as [K|K];[exact (conj F K)|]|];
 exfalso;apply (earlier _ _ H U q Q W D C T);[unfold wbd;intuition congruence|exact E|unfold wbd;intuition congruence|exact E].
Qed.
End PipelineLoadGroup.
