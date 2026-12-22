"""Seedable pass ordering over a corpus of checked control-flow graphs."""
import gymnasium as gym
import numpy as np

from .core import default_passes, kernel, trace, CANCELLATIONS, FOLD_PASSES
from .metrics import metrics


class PassOrderEnv(gym.Env):
    actions = (*CANCELLATIONS, "merge-rz", *FOLD_PASSES, "stop")
    fields = ("qubits", "blocks", "gates", "two_qubit", "measurements", "path_depth_bound", "cost")

    def __init__(self, circuits, budget=8):
        self.circuits = [kernel(ir) for ir in circuits]
        if not self.circuits or budget < 1:
            raise ValueError("positive budget and a nonempty corpus required")
        self.enabled = [set(default_passes(ir)) | {"stop"} for ir in self.circuits]
        self.budget = budget
        self.action_space = gym.spaces.Discrete(len(self.actions))
        self.observation_space = gym.spaces.Box(0, np.inf, (len(self.fields)+1,), np.float64)

    def observe(self):
        m = metrics(self.ir)
        return np.array([m[k] for k in self.fields] + [self.remaining], dtype=np.float64)

    def reset(self, *, seed=None, options=None):
        super().reset(seed=seed)
        if seed is not None:
            self.action_space.seed(seed)
        self.index = (options or {}).get("index")
        if self.index is None:
            self.index = int(self.np_random.integers(len(self.circuits)))
        self.ir = self.circuits[self.index]
        self.history = []
        self.remaining = self.budget
        self.mask = tuple(int(a in self.enabled[self.index]) for a in self.actions)
        return self.observe(), {"index": self.index, "action_mask": self.mask}

    def step(self, action):
        if not self.action_space.contains(action) or self.remaining == 0:
            raise ValueError("invalid action or episode finished")
        name = self.actions[action]
        before = metrics(self.ir)["cost"]
        stop = name == "stop"
        enabled = self.mask[action]
        if stop:
            self.remaining = 0
        else:
            if enabled:
                self.ir, rows = trace(self.ir, [name])
                self.history.extend(rows)
            self.remaining -= 1
        reward = float(before - metrics(self.ir)["cost"])
        info = {"index": self.index, "trace": list(self.history), "action_mask": self.mask}
        if not enabled:
            info["unavailable"] = name
        return self.observe(), reward, stop, self.remaining == 0 and not stop, info
