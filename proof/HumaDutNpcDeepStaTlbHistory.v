From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutMatchFtqLogic HumaDutEdge HumaDutTrace.

From Huma Require Import HumaDutNpcDeepStaTlbMemory HumaDutCapture HumaDutPtwNextDWrite HumaNative.

From Huma Require Import HumaDutNpcDeepStaTlbWrite HumaDutRetire HumaDutInput HumaDutStq.

From Huma Require Import HumaDutNpcDeepStaTlbBitmap HumaDutPtwNextDLayout HumaDutPtwNextAligned.
Module NpcDeepStaTlbHistory.
Import NpcDeepStaTlbBitmap NpcDeepStaTlbWrite.
Lemma edge init env s j:
 DutTrace.legal init env s (S j) ->
 let st:=fst(s j) in
 bitmap (fst(s(S j)))=if flag (env j) 2 then word st 295600 else 0.
Proof.
 intros L st. pose proof (DutEdge.previous _ _ _ _ L) as J.
 destruct (DutEdge.at_edge _ _ _ _ L) as [a [T U]].
 pose proof (Capture.capture _ _ _ T U 64 (Tap 236228 64 None 849 256) (Tap 295593 64 None 808 525)
  ltac:(vm_compute;repeat split)) as B.
 change (bitmap (fst(s(S j)))=word st 295593) in B. rewrite B.
 destruct (DutInput.at_edge _ _ _ _ J) as [d [H [K Q]]].
 destruct (Q _ _ _ Retire.reset_row) as [v [X V]].
 change (0<=v<2) in X. change (sfind 2 (env j)=value 1 v) in V.
 pose proof (K _ _ _ Retire.reset_row) as E.
 change (rd d st 2=sfind 2 (env j)) in E. rewrite V in E.
 destruct (bool1 _ X) as [b ->].
 pose proof (LoadLogic.mux _ _ H 295593 808 525 64 2 (node 295600) (RV.lit 64 0) b _ 0
   ltac:(vm_compute;reflexivity) ltac:(lia) E (PhysicalPc.get _ _ H 295600 64 808 236 ltac:(vm_compute;auto))
   ltac:(split;[lia|reflexivity])) as A.
 unfold flag,word at 2. rewrite V. destruct b;exact (MatchFtqBus.same _ _ _ _ _ A).
Qed.
Lemma prior init env s j q:
 DutTrace.legal init env s (S j) -> 0<=q<64 -> present (fst(s(S j))) q=true ->
 DutTrace.signal (env j) 2 1 1 /\ (present (fst(s j)) q=true \/ NpcDeepStaTlbWrite.write (fst(s j)) q=true).
Proof.
 intros L Q. unfold present at 1. rewrite (edge _ _ _ _ L).
 pose proof (DutEdge.previous _ _ _ _ L) as J.
 destruct (Stq.on_trace _ _ _ _ J) as [d [H U]].
 rewrite (gate d _ H U). destruct (flag (env j) 2) eqn:E;[|rewrite Z.testbit_0_l;discriminate].
 destruct (_=?_);[rewrite Z.testbit_0_l;discriminate|].
 intro B. split.
 - destruct (DutInput.at_edge _ _ _ _ J) as [a [_ [_ P]]].
   destruct (P _ _ _ Retire.reset_row) as [v [X V]].
   change (sfind 2 (env j)=value 1 v) in V.
   unfold flag,word in E. rewrite V in E. change ((v=?1)=true) in E. apply Z.eqb_eq in E. subst v. exact (conj X V).
 - unfold NpcDeepStaTlbWrite.write. unfold NpcDeepStaTlbBitmap.set in B.
   destruct (NpcDeepStaTlbMemory.enabled _) eqn:Y;[|left;exact B].
   rewrite Z.lor_spec,(posted _ _ H q Q) in B. exact (proj1 (orb_true_iff _ _) B).
Qed.

Theorem synchronized init env s j q:DutTrace.legal init env s j -> (0<j)%nat ->
 0<=q<64 -> present (fst(s j)) q=true ->
 exists t, PtwDWrite.last_write s j q t /\ DutTrace.signal (env t) 2 1 1 /\
 level (fst(s j)) q=level_in (fst(s t)) /\ page (fst(s j)) q=page_in (fst(s t)) /\
 PtwDLayout.read (fst(s j)) q=PtwAligned.packet (fst(s t)) false.
Proof.
 induction j as [|j IH];[lia|]. intros L J Q V.
 destruct (prior _ _ _ _ _ L Q V) as [R B].
 assert (D:(0<j)%nat).
 { destruct j as [|j];[|lia]. destruct L as (m & ins & outs & rows & _ & _ & _ & _ & _ & Y & _).
   discriminate (Retire.unique _ _ _ _ _ R Y). }
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (NpcDeepStaTlbWrite.sync _ _ _ _ q P R) as E.
 destruct (step _ _ _ _ _ L Q) as [A F]. rewrite E in A,F,B.
 assert (T:In q PtwDLayout.ways).
 { unfold PtwDLayout.ways. apply in_map_iff. exists (Z.to_nat q). split;[lia|apply in_seq;lia]. }
 pose proof (PtwDWrite.step _ _ _ _ _ L T) as S0. cbv zeta in A,F,S0.
 destruct (PtwDWrite.write (fst(s j)) q) eqn:K.
 - exists j. split;[split;[lia|split;[exact K|intros;lia]]|].
   exact (conj R (conj A (conj F S0))).
 - destruct B as [B|B];[|discriminate].
   destruct (IH P D Q B) as (t&[U [X Y]]&W&C&G&M).
   exists t. split.
   + split;[lia|]. split;[exact X|]. intros u I. destruct (Nat.eq_dec u j) as [->|O];[exact K|apply Y;lia].
   + exact (conj W (conj (eq_trans A C) (conj (eq_trans F G) (eq_trans S0 M)))).
Qed.
End NpcDeepStaTlbHistory.
