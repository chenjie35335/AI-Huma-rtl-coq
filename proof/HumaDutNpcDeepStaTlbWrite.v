From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutLoadCore.
Import Bus LoadLogic.

From Huma Require Import HumaDutArbBus.

From Huma Require Import HumaDutGuard HumaDutReadRoute HumaDutEdge HumaDutTrace.

From Huma Require Import HumaDutNpcDeepStaTlbMask HumaDutNpcDeepStaTlbMemory
 HumaDutNpcDeepStaTlbRows HumaDutStqWrite HumaDutCapture HumaDutPtwNextDMask HumaDutPtwNextDWrite
 HumaDutPtwNextDArray HumaNative.

From Huma Require Import HumaDutNpcDeepStaTlbForm HumaDutWalkNextBarePhase HumaDutPtwNextLineWrite
 HumaDutMatchDiagTrace HumaDutMatchFtqEdge HumaDutPtwNext HumaDutInput.
From Huma Require Import HumaDutRetire.
Module NpcDeepStaTlbWrite.
Import NpcDeepStaTlbMemory NpcDeepStaTlbForm StqWrite ArbBus.
Definition write st q:=enabled st && (q=?PtwDMask.tail st).
Lemma slice d st q o w :
 observed d st -> 0<=q<64 -> 0<=o -> 0<w -> o+w<=60 ->
 cut (data st) (pos q o) w=
 if write st q then cut (val st fan) (pos q o) w else cut (val st entries) (pos q o) w.
Proof.
 intros H Q O W F. destruct (NpcDeepStaTlbMask.shape _ _ H) as [T M].
 assert (J:0<=pos q o /\ pos q o+w<=3840) by (unfold pos,NpcDeepStaTlbMask.start;lia).
 unfold data,write. destruct (enabled st);[|reflexivity]. cbn [andb].
 assert (K:forall j,0<=j<w -> Z.testbit (NpcDeepStaTlbMask.mask st) (j+pos q o)=(q=?PtwDMask.tail st)).
 { intros j R. rewrite M. replace (j+pos q o) with (j+o+NpcDeepStaTlbMask.start q)
   by (unfold pos;lia). exact (PtwLineWrite.mask_bit _ _ (j+o) T Q ltac:(lia)). }
 destruct (q =? PtwDMask.tail st) eqn:G;
   apply Z.bits_inj;intro j;unfold cut;rewrite !MatchDiagTrace.slice_bits by lia;
   destruct ((j <? 0) || (w <=? j)) eqn:E;[reflexivity| |reflexivity|];
   rewrite orb_false_iff,Z.ltb_ge,Z.leb_gt in E;unfold updated;
   rewrite Z.lor_spec,!Z.land_spec,MatchFtqEdge.invert_bit by lia;
   rewrite (K j ltac:(lia));cbn [andb orb negb];now rewrite ?orb_false_r.
Qed.
Lemma transfer init env s j q r o w:
 DutTrace.legal init env s (S j) -> 0<=q<64 -> 0<=o -> 0<w -> o+w<=60 -> layout q r o w ->
 let st:=fst(s j) in
 word (fst(s(S j))) (NpcDeepStaTlbRows.tag q+r)=
 if write st q then cut (word st 284384) (1+o) w else word st (NpcDeepStaTlbRows.tag q+r).
Proof.
 intros L Q O W F [A [B C]] st. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]]. fold st in H.
 pose proof (Capture.capture _ _ _ H U _ _ _ C) as T.
 assert (Z:forall m, pick m w (target q r w)=word m (NpcDeepStaTlbRows.tag q+r)).
 { intro m. unfold target,port. destruct (_<?_);reflexivity. }
 rewrite Z in T. unfold Capture.sample,Capture.shifted in T. cbn [source offset size] in T. rewrite andb_false_r in T.
 change (word (fst(s(S j))) (NpcDeepStaTlbRows.tag q+r)=cut (word st 295591) (pos q o) w) in T.
 rewrite T,(bus_value d st H),(slice _ _ _ _ _ H Q O W F).
 assert (J:0<=NpcDeepStaTlbMask.start q /\ NpcDeepStaTlbMask.start q+60<=3840) by (unfold NpcDeepStaTlbMask.start;lia).
 destruct (write st q).
 - unfold pos. rewrite <- (WalkPhase.nested (val st fan) (NpcDeepStaTlbMask.start q) 60 o w ltac:(lia) O W F).
   rewrite (ArbBus.slice d st fan (NpcDeepStaTlbMask.start q) 60 (Some fresh) H (proj1 NpcDeepStaTlbMemory.source) (proj1 J) ltac:(lia)
      ltac:(rewrite (proj2 NpcDeepStaTlbMemory.source);lia) B).
   exact (WalkPhase.nested (word st 284384) 1 60 o w ltac:(lia) O W F).
 - rewrite (ArbBus.slice d st entries (pos q o) w _ H (proj1 memory) ltac:(unfold pos;lia) W
   ltac:(rewrite (proj2 memory);unfold pos;lia) A). exact (Z st).
Qed.

Lemma sync init env s j q:DutTrace.legal init env s j ->
 DutTrace.signal (env j) 2 1 1 ->
 write (fst(s j)) q=PtwDWrite.write (fst(s j)) q.
Proof.
 intros L R. destruct (DutInput.at_edge _ _ _ _ L) as [d [H [W _]]].
 assert (Run : PhysicalGuard.read d (fst(s j)) 2 true) by exact (eq_trans (W _ _ _ Retire.reset_row) (proj2 R)).
 pose proof (tap_bit _ _ H 90018 807 400 ltac:(vm_compute;auto)) as G.
 pose proof (ReadRoute.bit_value _ _ _ _ (PtwNext.land _ _ H 155765 807 435 (node 2) (node 90018) _ _
    ltac:(vm_compute;reflexivity) Run G)) as T.
 unfold write,PtwDWrite.write,PtwDArray.enabled,enabled. now rewrite T.
Qed.
Definition level st q:=word st (NpcDeepStaTlbRows.tag q).
Definition page st q:=word st (NpcDeepStaTlbRows.tag q+2).
Definition page_in st:=cut (word st 284384) 9 20.
Definition level_in st:=cut (word st 284384) 29 1.
Lemma step init env s j q:DutTrace.legal init env s (S j) -> 0<=q<64 ->
 let st:=fst(s j) in let next:=fst(s(S j)) in
 level next q=(if write st q then level_in st else level st q) /\
 page next q=(if write st q then page_in st else page st q).
Proof.
 intros L Q st next. destruct (cert _ Q) as [A [B _]].
 pose proof (transfer _ _ _ _ q 0 28 1 L Q ltac:(lia) ltac:(lia) ltac:(lia) A) as X.
 rewrite Z.add_0_r in X. split;[exact X|].
 exact (transfer _ _ _ _ q 2 8 20 L Q ltac:(lia) ltac:(lia) ltac:(lia) B).
Qed.
End NpcDeepStaTlbWrite.
