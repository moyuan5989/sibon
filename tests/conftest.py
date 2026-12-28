import pytest


@pytest.fixture(autouse=True)
def _own_cache(tmp_path_factory: pytest.TempPathFactory, monkeypatch: pytest.MonkeyPatch) -> None:
    """No test sees the answers that the solver gave to the user or to another test."""
    monkeypatch.setenv("SIBON_CACHE_DIR", str(tmp_path_factory.mktemp("cache")))
