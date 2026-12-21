/-
  Copyright (c) 2026 Alex Newman. All rights reserved.
  SPDX-License-Identifier: AGPL-3.0-or-later
-/
import LeanSilicon.Daemon

unsafe def main (args : List String) : IO UInt32 :=
  LeanSilicon.Daemon.main args
