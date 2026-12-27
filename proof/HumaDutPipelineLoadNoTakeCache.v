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

From Huma Require Import HumaDutNpcDeepLdGate HumaDutNpcDeepLdMmio HumaDutExLoadAgPins
 HumaDutNpcBankCheck.
From Huma Require Import HumaDutNpcDeepLdEval.
From Huma Require Import HumaDutNpcDeepLdWires.
From Huma Require Import HumaDutNpcDeepLdKeep HumaDutNpcDeepLdResponse HumaDutNpcDeepLdIqRpPipe.
Module PipelineLoadNoTakeCache.
Import NpcDeepLdKeep NpcDeepLdResponse.
Import ReadZero NpcBankCheck NpcDeepLdEval NpcDeepLdWires.
Local Opaque NpcDeepLdGate.route ExLoadAgPins.route wires.
From Huma Require Import HumaDutPipelineWriteRows HumaDutPipelineWriteDc HumaDutPipelineLoadWordMux.
Definition joined n:=let q:=Z.of_nat n in
 (PipelineWriteRows.bank false q=?id (wires q 33%nat)).
Lemma cert:forallb joined (seq 0 64)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma quiet_or_vacant d st q:observed d st -> 0<=q<64 ->
 (state st q<>2 \/ NpcDeepLdIqRpPipe.vacant st q) -> state st q<>3 ->
 flag st (PipelineWriteRows.bank false q)=false /\ PipelineLoadWordMux.cached st q=false.
Proof.
 intros H Q X Z.
 pose proof (proj1 (forallb_forall _ _) cert (Z.to_nat q) ltac:(apply in_seq;lia)) as Y.
 unfold joined in Y. rewrite Z2Nat.id in Y by lia. apply Z.eqb_eq in Y.
 unfold PipelineLoadWordMux.cached, PipelineWriteDc.returned.
 rewrite Y,(proj2 (PipelineWriteDc.linked_q _ Q)).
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
 destruct (andb_prop _ _ Vaaabbb) as [C8 C9]. clear Vaaabbb.
 destruct (andb_prop _ _ Vaab) as [Vaaba Vaabb]. clear Vaab.
 destruct (andb_prop _ _ Vaaba) as [Vaabaa Vaabab]. clear Vaaba.
 destruct (andb_prop _ _ Vaabaa) as [C10 C11]. clear Vaabaa.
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
 pose proof (status d st H (p 41%nat) (state st q) (width_ok _ _ _ C1) ltac:(rewrite C6;reflexivity)) as H245642.
 unfold wiretest in C21. unfold mux4 in C23.
 pose proof (mux _ _ H _ _ _ _ _ _ _ _ 6 (state st q) (drive_ok _ _ _ _ C23) ltac:(lia)
    (tap_bit _ _ H _ _ _ (width_of _ _ _ (drive_ok _ _ _ _ C21))) ltac:(split;[lia|reflexivity]) H245642) as H358781.

 assert (H129658:flag st (id (p 34%nat))=false).
 { destruct X as [X|A].
   - pose proof (unequal d st H _ _ _ 2 (if flag st (id (p 38%nat)) then 6 else state st q) C24 ltac:(destruct (flag st (id (p 38%nat)));lia) ltac:(lia) H358781) as H129656.
 pose proof (andr d st H _ _ _ _ C25 C26 H129656) as H129658.
     exact (off_value _ _ _ H129658).
   - pose proof (flag_off d st H (p 35%nat) (width_ok _ _ _ C26) (NpcDeepLdIqRpPipe.absent d st q H Q A)) as G.
     unfold wiretest in C25. unfold test in C24.
     exact (off_value _ _ _ (logical _ _ H _ _ _ false _ (drive_ok _ _ _ _ C25) G
       (tap_bit _ _ H _ _ _ (width_of _ _ _ (drive_ok _ _ _ _ C24))))). }
 pose proof (flag_off d st H (p 34%nat) (width_of _ _ _ (drive_ok _ _ _ _ C25)) H129658) as Off.
 pose proof (andl d st H _ _ _ _ C27 C28 Off) as H129660.
 pose proof (branch d st H _ _ _ _ _ _ C29 C30 H129660 H358781) as H358780.
 pose proof (unequal d st H _ _ _ 3 (if flag st (id (p 38%nat)) then 6 else state st q) C31 ltac:(destruct (flag st (id (p 38%nat)));lia) ltac:(lia) H358780) as H129662.
 pose proof (andr d st H _ _ _ _ C32 C33 H129662) as H129663.
 pose proof (andl d st H _ _ _ _ C34 C35 H129663) as H129666.
 rewrite (off_value _ _ _ H129660),(off_value _ _ _ H129666). auto.
Qed.
Lemma quiet d st q:observed d st -> 0<=q<64 ->
 state st q<>2 -> state st q<>3 ->
 flag st (PipelineWriteRows.bank false q)=false /\ PipelineLoadWordMux.cached st q=false.
Proof. intros H Q X Z. exact (quiet_or_vacant _ _ _ H Q (or_introl X) Z). Qed.
Theorem source d st q:observed d st -> 0<=q<64 ->
 PipelineLoadWordMux.cached st q=true -> state st q=2 \/ state st q=3.
Proof.
 intros H Q T. destruct (Z.eq_dec (state st q) 2);[auto|]. destruct (Z.eq_dec (state st q) 3);[auto|].
 rewrite (proj2 (quiet _ _ _ H Q n n0)) in T. discriminate.
Qed.
End PipelineLoadNoTakeCache.
